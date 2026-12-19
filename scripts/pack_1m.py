#!/usr/bin/env python3
"""Deterministic, read-only Wave-24 pack-1m scoping & upstream pin packager.

Scopes `third_party/libcrux/libcrux-ml-kem` without writing inside the pinned
upstream clone, respects secret/binary exclusions, computes deterministic
SHA-256 digests and token budgets (`ceil(utf8_bytes / 3.8)`), and emits
`artifacts/pack_1m_manifest.json` + `artifacts/upstream_pin.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import subprocess
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

EXCLUDED_DIRS = {
    ".git",
    ".lake",
    "target",
    "node_modules",
    "__pycache__",
    ".pytest_cache",
    ".venv",
    "extracts",
    "proofs",
}

SECRET_PATTERNS = (
    re.compile(r"(?i)^\.env(\..+)?$"),
    re.compile(r"(?i).*\.(pem|key|p12|pfx)$"),
    re.compile(r"(?i)^id_(rsa|ed25519|ecdsa).*$"),
    re.compile(r"(?i).*(secret|token|credential).*\.json$"),
)

CORE_MLKEM_SCOPED_FILES = (
    "libcrux-ml-kem/Cargo.toml",
    "libcrux-ml-kem/src/lib.rs",
    "libcrux-ml-kem/src/constants.rs",
    "libcrux-ml-kem/src/constant_time_ops.rs",
    "libcrux-ml-kem/src/vector/traits.rs",
    "libcrux-ml-kem/src/vector/portable/arithmetic.rs",
    "libcrux-ml-kem/src/vector/portable/compress.rs",
    "libcrux-ml-kem/src/vector/portable/ntt.rs",
    "libcrux-ml-kem/src/vector/portable/serialize.rs",
    "libcrux-ml-kem/src/vector/portable/sampling.rs",
    "libcrux-ml-kem/src/ntt.rs",
    "libcrux-ml-kem/src/invert_ntt.rs",
    "libcrux-ml-kem/src/polynomial.rs",
    "libcrux-ml-kem/src/serialize.rs",
    "libcrux-ml-kem/src/sampling.rs",
    "libcrux-ml-kem/src/matrix.rs",
    "libcrux-ml-kem/src/ind_cca.rs",
    "libcrux-ml-kem/src/ind_cca/incremental/types.rs",
    "libcrux-ml-kem/src/vector/avx2/arithmetic.rs",
    "libcrux-ml-kem/src/vector/avx2/compress.rs",
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def is_secret_name(name: str) -> bool:
    return any(p.match(name) for p in SECRET_PATTERNS)


def is_binary_bytes(data: bytes) -> bool:
    return b"\x00" in data[:8192]


def priority_tier(rel: str) -> int:
    low = rel.lower()
    if any(
        k in low
        for k in (
            "constant_time_ops",
            "portable/arithmetic",
            "portable/compress",
            "portable/ntt",
            "portable/serialize",
            "portable/sampling",
            "incremental/types",
            "ind_cca.rs",
            "vector/traits",
        )
    ):
        return 0
    if any(k in low for k in ("ntt.rs", "invert_ntt.rs", "polynomial.rs", "serialize.rs", "sampling.rs", "matrix.rs", "constants.rs")):
        return 1
    if low.endswith(".rs"):
        return 2
    return 3


def pack_repo(
    target_root: Path,
    *,
    max_tokens: int = 500_000,
    include_exts: tuple[str, ...] = (".rs", ".toml", ".md"),
) -> dict[str, Any]:
    root = target_root.resolve()
    if max_tokens <= 0 or max_tokens > 800_000:
        raise ValueError(f"max_tokens must be in (0, 800000], got {max_tokens}")

    candidates: list[tuple[int, str, Path]] = []
    excluded_reasons: dict[str, int] = {}

    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in EXCLUDED_DIRS)
        base = Path(dirpath)
        for fname in sorted(filenames):
            fpath = base / fname
            rel = fpath.relative_to(root).as_posix()
            if is_secret_name(fname):
                excluded_reasons["secret_pattern"] = excluded_reasons.get("secret_pattern", 0) + 1
                continue
            if include_exts and fpath.suffix.lower() not in include_exts:
                excluded_reasons["extension_filtered"] = excluded_reasons.get("extension_filtered", 0) + 1
                continue
            raw = fpath.read_bytes()
            if is_binary_bytes(raw):
                excluded_reasons["binary_blob"] = excluded_reasons.get("binary_blob", 0) + 1
                continue
            candidates.append((priority_tier(rel), rel, fpath))

    candidates.sort(key=lambda t: (t[0], t[1]))

    included: list[dict[str, Any]] = []
    truncated: list[str] = []
    total_bytes = 0
    total_tokens = 0
    for tier, rel, fpath in candidates:
        raw = fpath.read_bytes()
        toks = math.ceil(len(raw) / 3.8)
        if total_tokens + toks > max_tokens:
            truncated.append(rel)
            excluded_reasons["token_budget_truncated"] = excluded_reasons.get("token_budget_truncated", 0) + 1
            continue
        total_bytes += len(raw)
        total_tokens += toks
        included.append(
            {
                "rel_path": rel,
                "priority_tier": tier,
                "utf8_bytes": len(raw),
                "estimated_tokens": toks,
                "sha256": sha256_bytes(raw),
            }
        )

    return {
        "schema_version": "connectome.pack_1m.manifest.v1",
        "ok": True,
        "read_only": True,
        "gpu_vram_mib": 0,
        "target_root": "third_party/libcrux/libcrux-ml-kem",
        "max_tokens": max_tokens,
        "files_included": len(included),
        "files_truncated": len(truncated),
        "total_utf8_bytes": total_bytes,
        "estimated_tokens": total_tokens,
        "excluded_reasons": dict(sorted(excluded_reasons.items())),
        "files": included,
    }


def write_upstream_pin(repo_root: Path) -> dict[str, Any]:
    upstream = (repo_root / "third_party" / "libcrux").resolve()
    commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=str(upstream), text=True
    ).strip()
    commit_date = subprocess.check_output(
        ["git", "show", "-s", "--format=%cI", "HEAD"], cwd=str(upstream), text=True
    ).strip()

    file_hashes: dict[str, str] = {}
    for rel in CORE_MLKEM_SCOPED_FILES:
        p = upstream / rel
        if not p.is_file():
            raise FileNotFoundError(f"Expected core ML-KEM file missing: {p}")
        file_hashes[rel] = sha256_bytes(p.read_bytes())

    pin = {
        "schema_version": "libcrux-codecert-upstream-pin-v1",
        "upstream_repo": "https://github.com/cryspen/libcrux",
        "crate_name": "libcrux-ml-kem",
        "crate_version": "0.0.13",
        "upstream_commit": commit,
        "upstream_commit_date": commit_date,
        "upstream_license": "Apache-2.0",
        "pinned_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "core_source_sha256": file_hashes,
    }
    return pin


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic ML-KEM pack-1m & upstream pin tool")
    parser.add_argument("repo_root", type=Path)
    parser.add_argument("--max-tokens", type=int, default=500_000)
    args = parser.parse_args()

    repo_root = args.repo_root.resolve()
    mlkem_root = repo_root / "third_party" / "libcrux" / "libcrux-ml-kem"
    manifest = pack_repo(mlkem_root, max_tokens=args.max_tokens)
    pin = write_upstream_pin(repo_root)

    art_dir = repo_root / "artifacts"
    art_dir.mkdir(parents=True, exist_ok=True)
    (art_dir / "pack_1m_manifest.json").write_bytes(
        (json.dumps(manifest, indent=2) + "\n").encode("utf-8")
    )
    (art_dir / "upstream_pin.json").write_bytes(
        (json.dumps(pin, indent=2) + "\n").encode("utf-8")
    )
    print(
        f"pack-1m OK: {manifest['files_included']} files, "
        f"{manifest['estimated_tokens']}/{manifest['max_tokens']} est. tokens, "
        f"commit={pin['upstream_commit'][:12]}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
