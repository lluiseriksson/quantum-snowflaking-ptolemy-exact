#!/usr/bin/env python3
"""Independent adversarial verification suite (pytest -W error) for:
Exact Snowflaking Phase Transitions, Euler-Schoenberg Sphere Embeddability,
and Ptolemaic Geometry of Quantum State Spaces.
"""

import hashlib
import json
import os
import subprocess
import sys

import mpmath as mp
import numpy as np
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CERT_DIR = os.path.join(REPO_ROOT, "certificates")


# ---------------------------------------------------------------------------
# 1. Exact-Q Certificate Manifest & AST Purity Integrity
# ---------------------------------------------------------------------------

def test_manifest_and_all_14_certificates():
    mpath = os.path.join(CERT_DIR, "MANIFEST.json")
    assert os.path.exists(mpath), "MANIFEST.json missing"
    with open(mpath, "r", encoding="utf-8") as fh:
        manifest = json.load(fh)
    assert manifest["total"] == 14
    assert manifest["all_verified"] is True
    for entry in manifest["certificates"]:
        fpath = os.path.join(CERT_DIR, entry["file"])
        assert os.path.exists(fpath)
        with open(fpath, "rb") as fh:
            raw = fh.read()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
        data = json.loads(raw.decode("utf-8"))
        assert data["verified"] is True


def test_ast_purity_certificate_c14():
    with open(os.path.join(CERT_DIR, "C14.json"), "r", encoding="utf-8") as fh:
        c14 = json.load(fh)
    assert c14["float_literals"] == 0
    assert c14["float_calls"] == 0
    assert c14["div_ops"] == 0
    assert c14["pow_ops"] == 0
    assert c14["limit_denom_calls"] == 0
    script_path = os.path.join(REPO_ROOT, "src", "python", "verify_zero_float.py")
    with open(script_path, "rb") as fh:
        raw = fh.read()
    assert hashlib.sha256(raw).hexdigest() == c14["script_sha256"]


# ---------------------------------------------------------------------------
# 2. Theorem 1: Euler-Schoenberg Sphere Embeddability & Mixed Bloch Ball D_2
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("alpha", [0.1, 0.25, 0.5, 0.75, 0.99])
def test_euler_schoenberg_series_accuracy(alpha):
    mp.mp.dps = 40
    al = mp.mpf(str(alpha))
    for t_val in [mp.mpf("-0.6"), mp.mpf("0.0"), mp.mpf("0.45")]:
        lhs = mp.sin(al * mp.acos(t_val))
        s = mp.sin(al * mp.pi / 2)
        for m in range(1, 35):
            prod = al * al
            for j in range(1, m):
                prod *= (4 * j * j - al * al)
            c_even = mp.sin(al * mp.pi / 2) * prod / mp.factorial(2 * m)
            assert c_even > 0
            s -= c_even * (t_val ** (2 * m))
        for m in range(0, 35):
            prod = al
            for j in range(1, m + 1):
                prod *= ((2 * j - 1) ** 2 - al * al)
            c_odd = mp.cos(al * mp.pi / 2) * prod / mp.factorial(2 * m + 1)
            assert c_odd > 0
            s -= c_odd * (t_val ** (2 * m + 1))
        assert abs(lhs - s) < mp.mpf("1e-12")


def test_mixed_bloch_ball_isometry_and_negative_type():
    rng = np.random.default_rng(2026)
    # Generate 24 random mixed qubit states in D_2(C) (Bloch ball B^3)
    pts = []
    rhos = []
    sig_x = np.array([[0, 1], [1, 0]], dtype=complex)
    sig_y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sig_z = np.array([[1, 0], [0, -1]], dtype=complex)
    for _ in range(24):
        v = rng.standard_normal(3)
        r = rng.uniform(0.0, 1.0) ** (1.0 / 3.0)
        u = r * v / np.linalg.norm(v)
        pts.append(np.append(u, np.sqrt(max(1.0 - np.dot(u, u), 0.0))))
        rho = 0.5 * (np.eye(2) + u[0] * sig_x + u[1] * sig_y + u[2] * sig_z)
        rhos.append(rho)
    # Check exact isometry d_BW(rho_u, rho_v) == 2 sin(theta/4) and negative type!
    n = len(rhos)
    D_mat = np.zeros((n, n))
    for i in range(n):
        for j in range(i + 1, n):
            w, V = np.linalg.eigh(rhos[i])
            srho = (V * np.sqrt(np.maximum(w, 0.0))) @ V.conj().T
            M = srho @ rhos[j] @ srho
            M = 0.5 * (M + M.conj().T)
            fid = float(np.sum(np.sqrt(np.maximum(np.linalg.eigvalsh(M), 0.0))))
            d_bw_val = np.sqrt(max(2.0 - 2.0 * fid, 0.0))
            c = np.clip(np.dot(pts[i], pts[j]), -1.0, 1.0)
            d_s3_val = 2.0 * np.sin(np.arccos(c) / 4.0)
            assert abs(d_bw_val - d_s3_val) < 1e-12
            D_mat[i, j] = D_mat[j, i] = d_bw_val
    J = np.eye(n) - np.ones((n, n)) / n
    eigs = np.linalg.eigvalsh(J @ D_mat @ J)
    assert np.max(eigs) <= 1e-12


@pytest.mark.parametrize("l", [1, 2, 3, 4, 5, 6, 7])
def test_s3_gegenbauer_closed_form_quadrature(l):
    mp.mp.dps = 30
    q = mp.quad(lambda th: mp.sin(th / 4) * mp.sin(th) * mp.sin((l + 1) * th), [0, mp.pi])
    sgn = 1 if (l % 2 == 0) else -1
    closed = -mp.mpf(1) / 8 * (1 - sgn * mp.sqrt(2) / 2) * (
        1 / (mp.mpf(l * l) - mp.mpf(1) / 16) - 1 / (mp.mpf((l + 2) ** 2) - mp.mpf(1) / 16)
    )
    assert abs(q - closed) < mp.mpf("1e-20")
    assert closed < 0


# ---------------------------------------------------------------------------
# 3. Theorem 2: Snowflaking Phase Transition on CP^2, RP^2, RP^3, HP^2
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("p,k_pos", [(0.95, 2), (0.80, 4), (0.60, 6), (0.50, 10), (0.40, 20)])
def test_cp2_positive_jacobi_modes(p, k_pos):
    mp.mp.dps = 30
    s = mp.mpf(str(p)) / 2
    pts = [mp.mpf(i) / 10 for i in range(11)]
    val = mp.quad(lambda u: ((1 - u) ** s) * mp.jacobi(k_pos, 1, 0, 2 * u * u - 1) * (1 - u * u) * 2 * u, pts)
    assert val > 0


def test_rp2_critical_exponent_half_both_sides():
    mp.mp.dps = 35
    # At p = 1/2 (s = 1/4), verify I_{2k}(1/4) < 0 for k = 1..8
    s = mp.mpf("0.25")
    for k in range(1, 9):
        pts = [mp.mpf(i) / 8 for i in range(9)]
        val = mp.quad(lambda u: ((1 - u) ** s) * mp.legendre(2 * k, u), pts)
        assert val < 0
    # At p = 0.8 (s = 0.4 > 1/4), verify I_{2k}(0.4) > 0 at k = 6
    s_hi = mp.mpf("0.4")
    pts = [mp.mpf(i) / 12 for i in range(13)]
    val_pos = mp.quad(lambda u: ((1 - u) ** s_hi) * mp.legendre(12, u), pts)
    assert val_pos > 0


@pytest.mark.parametrize("p,k_pos", [(1.0, 2), (0.7, 2), (0.5, 6), (0.4, 10)])
def test_rp3_positive_chebyshev_modes(p, k_pos):
    mp.mp.dps = 30
    pv = mp.mpf(str(p))
    pts = [mp.pi / 2 * i / (2 * k_pos) for i in range(2 * k_pos + 1)]
    val = mp.quad(lambda phi: (mp.sin(phi / 2) ** pv) * mp.sin(phi) * mp.sin((2 * k_pos + 1) * phi), pts)
    assert val > 0


# ---------------------------------------------------------------------------
# 4. Theorem 3: Trace-Distance Rigidity Pi(D_3, d_1) = 4/3 & Sym Separation
# ---------------------------------------------------------------------------

def test_d3_trace_distance_ptolemy_ceiling_random():
    rng = np.random.default_rng(77)
    for _ in range(400):
        st = []
        for _ in range(4):
            A = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
            M = A @ A.conj().T
            st.append(M / np.trace(M).real)
        D = np.zeros((4, 4))
        for i in range(4):
            for j in range(i + 1, 4):
                diff = st[i] - st[j]
                e = np.linalg.eigvalsh(diff)
                d1_val = 0.5 * float(np.sum(np.abs(e)))
                op_val = float(np.max(np.abs(e)))
                assert abs(d1_val - op_val) < 1e-12
                D[i, j] = D[j, i] = d1_val
        for (i, j, k, l) in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
            assert D[i, j] * D[k, l] <= (4.0 / 3.0) * (D[i, k] * D[j, l] + D[i, l] * D[j, k]) + 1e-12


def test_quantum_vs_classical_parallelogram_separation():
    # Classical 5/4 witness
    p = [
        np.array([2 / 3, 2 / 15, 1 / 5]),
        np.array([0.0, 8 / 15, 7 / 15]),
        np.array([8 / 15, 0.0, 7 / 15]),
        np.array([2 / 15, 2 / 3, 1 / 5]),
    ]
    d = lambda a, b: 0.5 * float(np.sum(np.abs(a - b)))
    ratio_cl = (d(p[0], p[1]) * d(p[2], p[3])) / (d(p[0], p[2]) * d(p[1], p[3]) + d(p[0], p[3]) * d(p[1], p[2]))
    assert abs(ratio_cl - 1.25) < 1e-14

    # Quantum 4/3 witness in D_3(R)
    e1 = np.array([1.0, 0.0, 0.0])
    v = np.array([1.0 / 3.0, 2.0 * np.sqrt(2.0) / 3.0, 0.0])
    A = 1.5 * np.outer(e1, e1) - 0.5 * np.eye(3)
    B = 1.5 * np.outer(v, v) - 0.5 * np.eye(3)
    rhos = [(np.eye(3) + A) / 3, (np.eye(3) - A) / 3, (np.eye(3) + B) / 3, (np.eye(3) - B) / 3]
    for r in rhos:
        assert np.min(np.linalg.eigvalsh(r)) >= -1e-14
        assert abs(np.trace(r) - 1.0) < 1e-14
    dq = lambda X, Y: 0.5 * float(np.sum(np.abs(np.linalg.eigvalsh(X - Y))))
    ratio_q = (dq(rhos[0], rhos[1]) * dq(rhos[2], rhos[3])) / (
        dq(rhos[0], rhos[2]) * dq(rhos[1], rhos[3]) + dq(rhos[0], rhos[3]) * dq(rhos[1], rhos[2])
    )
    assert abs(ratio_q - 4.0 / 3.0) < 1e-14
    assert ratio_q > ratio_cl


# ---------------------------------------------------------------------------
# 5. Theorem 4 & Theorem 5: Pure Sine-Ptolemy & Ancilla d_sin Collapse
# ---------------------------------------------------------------------------

def test_sine_ptolemy_pure_states_and_bloch_ball():
    rng = np.random.default_rng(1234)
    bound = 1.0 + 1.0 / np.sqrt(2.0)
    # Test CP^3 pure states
    for _ in range(300):
        vecs = [rng.standard_normal(4) + 1j * rng.standard_normal(4) for _ in range(4)]
        vecs = [z / np.linalg.norm(z) for z in vecs]
        D = np.zeros((4, 4))
        for i in range(4):
            for j in range(i + 1, 4):
                D[i, j] = D[j, i] = np.sqrt(max(2.0 - 2.0 * abs(np.vdot(vecs[i], vecs[j])), 0.0))
        for (i, j, k, l) in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
            assert D[i, j] * D[k, l] <= bound * (D[i, k] * D[j, l] + D[i, l] * D[j, k]) + 1e-12
    # Test S^3 (mixed D_2)
    for _ in range(300):
        pts = [rng.standard_normal(4) for _ in range(4)]
        pts = [p / np.linalg.norm(p) for p in pts]
        D = np.zeros((4, 4))
        for i in range(4):
            for j in range(i + 1, 4):
                c = np.clip(np.dot(pts[i], pts[j]), -1.0, 1.0)
                D[i, j] = D[j, i] = 2.0 * np.sin(np.arccos(c) / 4.0)
        for (i, j, k, l) in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
            assert D[i, j] * D[k, l] <= bound * (D[i, k] * D[j, l] + D[i, l] * D[j, k]) + 1e-12


def test_ancilla_tangent_cone_dsin_collapse():
    # Verify exact limit Pi(D_3(R), d_sin) -> 1 + 1/sqrt(2) as t -> 0+
    def fid(r, s):
        w, V = np.linalg.eigh(r)
        sr = (V * np.sqrt(np.maximum(w, 0.0))) @ V.conj().T
        M = sr @ s @ sr
        M = 0.5 * (M + M.conj().T)
        return float(np.sum(np.sqrt(np.maximum(np.linalg.eigvalsh(M), 0.0))))

    for t, threshold in [(0.01, 1.70), (1e-4, 1.7070), (1e-6, 1.70710)]:
        st = []
        for k in [0, 2, 1, 3]:
            th = k * np.pi / 4.0
            u = np.array([0.0, np.cos(th), np.sin(th)])
            st.append((1.0 - t) * np.diag([1.0, 0.0, 0.0]) + t * np.outer(u, u))
        E = np.zeros((4, 4))
        for i in range(4):
            for j in range(i + 1, 4):
                f = min(fid(st[i], st[j]), 1.0)
                E[i, j] = E[j, i] = np.sqrt(max(1.0 - f * f, 0.0))
        ratio = (E[0, 1] * E[2, 3]) / (E[0, 2] * E[1, 3] + E[0, 3] * E[1, 2])
        assert ratio > threshold
        assert ratio < 1.0 + 1.0 / np.sqrt(2.0) + 1e-10
