"""End-to-end automated verification suite for LibcruxCodeCert."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent


def _env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    if env.get("SSL_CERT_FILE"):
        env.setdefault("CARGO_HTTP_CAINFO", env["SSL_CERT_FILE"])
    env.setdefault("CARGO_HTTP_CHECK_REVOKE", "false")
    return env


def test_lake_build_clean() -> None:
    proc = subprocess.run(
        ["lake", "build"],
        cwd=str(REPO_ROOT),
        env=_env(),
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert proc.returncode == 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}"


@pytest.mark.parametrize(
    "neg_file",
    [
        "neg/neg_barrett_cliff_false.lean",
        "neg/neg_compress_1665_false.lean",
        "neg/neg_ct_inverted_false.lean",
        "neg/neg_incremental_hash_false.lean",
        "neg/neg_pk_skip_condsub_false.lean",
    ],
)
def test_negative_controls_fail_mathematically(neg_file: str) -> None:
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-DwarningAsError=true",
            "-Dwarn.sorry=true",
            str(REPO_ROOT / neg_file),
        ],
        cwd=str(REPO_ROOT),
        env=_env(),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode != 0, f"Negative control unexpectedly passed: {neg_file}"
    combined = proc.stdout + proc.stderr
    assert "error:" in combined
    assert "invalid -D parameter" not in combined


def test_rust_harness_differential_and_bugs() -> None:
    proc = subprocess.run(
        ["cargo", "test", "--test", "differential_and_bugs", "--offline"],
        cwd=str(REPO_ROOT / "harness"),
        env=_env(),
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert proc.returncode == 0, f"cargo test failed:\n{proc.stdout}\n{proc.stderr}"
    assert "11 passed; 0 failed" in proc.stdout


def test_trust_boundary_under_5_percent() -> None:
    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "scripts" / "trust_audit.py"),
            "boundary",
            str(REPO_ROOT),
            "--max-unverified-ratio",
            "0.05",
            "--json",
        ],
        cwd=str(REPO_ROOT),
        env=_env(),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0, f"trust_audit boundary failed:\n{proc.stdout}\n{proc.stderr}"
    data = json.loads(proc.stdout)
    assert data["ok"] is True
    assert data["verdict"] == "PASS_TRUST_BOUNDARY"
    assert data["beta_audit"] <= 0.05
    assert data["counts"]["lean_forbidden_loc"] == 0
    assert data["counts"]["rust_unsafe_loc"] == 0
    assert data["packet_utf8_bytes"] <= 8192


def test_trust_audit_hard_negatives() -> None:
    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "scripts" / "trust_audit.py"),
            "self-test",
            str(REPO_ROOT),
            "--json",
        ],
        cwd=str(REPO_ROOT),
        env=_env(),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc.returncode == 0, f"self-test failed:\n{proc.stdout}\n{proc.stderr}"
    data = json.loads(proc.stdout)
    assert data["ok"] is True
    assert data["checks"]["silent_pass_mirage_detected"]["verdict"] == "FAIL_SILENT_PASS_MIRAGE"
    assert data["checks"]["hidden_unsafe_and_axiom_caught"]["ok"] is True


def test_cve_reintro_all_9_bugs_caught_and_isolated() -> None:
    proc = subprocess.run(
        [
            sys.executable,
            str(REPO_ROOT / "scripts" / "trust_audit.py"),
            "cve-reintro",
            str(REPO_ROOT),
            "--spec",
            str(REPO_ROOT / "artifacts" / "cve_reintro_spec.json"),
            "--timeout",
            "180",
            "--json",
        ],
        cwd=str(REPO_ROOT),
        env=_env(),
        capture_output=True,
        text=True,
        timeout=240,
    )
    assert proc.returncode == 0, f"cve-reintro failed:\n{proc.stdout}\n{proc.stderr}"
    data = json.loads(proc.stdout)
    assert data["ok"] is True
    assert data["verdict"] == "PASS_ALL_BUGS_CAUGHT"
    assert data["bugs_caught"] == 9
    assert data["bugs_total"] == 9
    assert data["live_third_party_untouched"] is True


def test_comparator_manifest_hashes_and_theorems() -> None:
    comp = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    comp_dm = json.loads((REPO_ROOT / "comparator" / "libcrux_mlkem.json").read_text(encoding="utf-8"))
    assert comp["theorem_names"] == comp_dm["theorem_names"]
    assert len(comp["theorem_names"]) == 36
    assert comp["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
    assert len(comp["paranoid_kernel_receipt"]["kernels_passed"]) == 5
    for rel, expected_sha in comp["file_sha256"].items():
        actual_sha = hashlib.sha256((REPO_ROOT / rel).read_bytes()).hexdigest()
        assert actual_sha == expected_sha, f"SHA-256 mismatch for {rel}"


def test_upstream_pin_and_pack1m_receipts() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    assert pin["upstream_commit"] == "ba253df469d83ff57f7bf2b94a17547fbb49f862"
    assert len(pin["core_source_sha256"]) == 20
    pack = json.loads((REPO_ROOT / "artifacts" / "pack_1m_manifest.json").read_text(encoding="utf-8"))
    assert pack["files_included"] == 83
    assert pack["estimated_tokens"] <= 500_000
    conf = json.loads((REPO_ROOT / "artifacts" / "conference_deposit_summary.json").read_text(encoding="utf-8"))
    assert conf["lean_lemmas_deposited"] == 36
    assert conf["total_deposited"] == 37
    assert conf["digest_bytes"] <= 6144
