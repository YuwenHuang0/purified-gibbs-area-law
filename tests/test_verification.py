"""Pytest regression suite for Rényi Entanglement Area Laws for Purified Gibbs States."""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

import verify_results as vr


def test_strict_json_and_metadata() -> None:
    vr.check_strict_json_and_metadata()


def test_paper_tables() -> None:
    vr.check_paper_tables()


def test_random_graphs_and_bound_validity() -> None:
    vr.check_random_graphs_and_bound_validity()


def test_live_hamiltonians_and_identities() -> None:
    vr.check_live_hamiltonians_and_identities()


def test_csv_and_pgf_exports() -> None:
    vr.check_csv_and_pgf_exports()


def test_lean_hygiene() -> None:
    vr.check_lean_hygiene()
