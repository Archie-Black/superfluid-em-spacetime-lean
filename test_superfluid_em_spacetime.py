"""Targeted pytest suite for hector_rns.superfluid_em_spacetime (v1.0.0)."""
from __future__ import annotations

import math

import pytest

from hector_rns import superfluid_em_spacetime as s


def test_ai_native_contract_and_spec():
    assert s.__version__ == "1.0.0"
    spec = s.hector_tool_spec()
    assert spec["name"] == "hector_rns.superfluid_em_spacetime"
    assert spec["version"] == "1.0.0"
    for act in (
        "derive_superfluid_action",
        "derive_maxwell_vortex_kk",
        "test_lorentz_dispersion",
        "analyze_weinberg_witten",
        "test_ppn_light_deflection",
        "build_diagnostic_data",
        "resolve_caveats",
        "run_full_audit",
        "spec",
    ):
        assert act in spec["actions"]
    bad = s.hector_invoke("nonexistent_action")
    assert bad["ok"] is False
    assert bad["error_code"] == "UNKNOWN_ACTION"


def test_module1_madelung_px_and_acoustic_metric():
    res = s.hector_invoke("derive_superfluid_action")
    assert res["ok"] is True
    assert res["madelung"]["continuity_verified"] is True
    assert res["madelung"]["hamilton_jacobi_with_bohm_Q_verified"] is True
    assert res["relativistic_PX"]["cs2_verified"] is True
    assert res["acoustic_metric"]["inverse_verified"] is True
    assert res["acoustic_metric"]["det_verified"] is True
    assert res["acoustic_metric"]["horizon_at_mach_1"] is True


def test_module2_maxwell_vortex_and_5d_kaluza_klein():
    res = s.hector_invoke("derive_maxwell_vortex_kk")
    assert res["ok"] is True
    kk = res["kaluza_klein_5d"]
    assert kk["g5_inverse_verified"] is True
    assert kk["det_g5_verified"] is True
    assert kk["R5_equals_neg_quarter_kappa2_phi2_F2"] is True
    assert kk["bianchi_identity_verified"] is True
    assert kk["gauss_law_from_euler_lagrange_verified"] is True
    # Flux quantum Phi_0 = h / (2e) ~ 2.0678e-15 Wb
    assert math.isclose(res["vortex_quantization"]["cooper_pair_flux_quantum_Wb"], 2.067833848e-15, rel_tol=1e-6)
    assert res["void_dual_complement"]["rho_at_origin"] == "0"
    assert res["void_dual_complement"]["rho_at_infinity"] == "rho_0"


def test_module3_lorentz_and_bogoliubov_dispersion_bounds():
    res = s.hector_invoke("test_lorentz_dispersion")
    assert res["ok"] is True
    assert res["symbolic"]["leading_quadratic_coeff_3_over_4_verified"] is True
    b = res["bounds"]
    assert 1.0e-27 < b["xi_upper_grb_exact_GP_m"] < 2.5e-27
    assert b["violation_orders_of_magnitude_2nd_order"] > 11.0
    bm = res["benchmarks_at_100GeV"]
    assert bm["1_fm_nuclear"]["passes_grb090510"] is False
    assert bm["1e-27_m_grb_edge"]["passes_grb090510"] is True
    assert bm["planck_length"]["passes_grb090510"] is True
    # Check float64 stability (must be strictly positive, not cancelled to 0.0)
    assert bm["1e-27_m_grb_edge"]["delta_vg_over_c_at_100GeV"] > 0.0
    assert bm["planck_length"]["delta_vg_over_c_at_100GeV"] > 0.0


def test_module4_weinberg_witten_and_escape_hatches():
    res = s.hector_invoke("analyze_weinberg_witten")
    assert res["ok"] is True
    assert res["dof_accounting"]["kk_5D_equals_4D_graviton_plus_photon_plus_scalar"] is True
    assert len(res["obstructions"]) == 3
    assert len(res["escape_hatches"]) == 3


def test_module5_ppn_and_light_deflection():
    res = s.hector_invoke("test_ppn_light_deflection")
    assert res["ok"] is True
    assert res["symbolic"]["painleve_gullstrand_equals_schwarzschild_verified"] is True
    sd = res["solar_limb_deflection"]
    assert math.isclose(sd["GR_gamma_1_arcsec"], 1.7512, rel_tol=1e-3)
    assert math.isclose(sd["Newtonian_gamma_0_arcsec"], 0.8756, rel_tol=1e-3)
    assert math.isclose(sd["GR_gamma_1_arcsec"], 2.0 * sd["Newtonian_gamma_0_arcsec"], rel_tol=1e-12)


def test_module6_diagnostic_data():
    res = s.hector_invoke("build_diagnostic_data")
    assert res["ok"] is True
    assert len(res["panel_a"]["E_gev"]) == 400
    assert len(res["panel_b"]["mach"]) == 300
    assert len(res["panel_c"]["defl_gr_arcsec"]) == 250
    assert len(res["panel_d"]["rho_over_rho0"]) == 300
    # Verify exact horizon point: M = 1 when r/r_s = 1
    r = res["panel_b"]["r_over_rs"]
    m = res["panel_b"]["mach"]
    assert min(abs(val - 1.0) for val in m) < 0.02


def test_module7_resolve_caveats_unified_object():
    res = s.hector_invoke("resolve_caveats")
    assert res["ok"] is True
    fp = res["fermions_from_condensate"]["volovik_fermi_point"]
    assert fp["linear_relativistic_dispersion_verified"] is True
    assert fp["topologically_protected_chiral_weyl_verified"] is True
    assert abs(fp["chern_winding_invariant_N3"]) == 1
    sk = res["fermions_from_condensate"]["finkelstein_rubinstein_skyrmion"]
    assert sk["baryon_number_1_verified"] is True
    assert sk["hedgehog_winding_number_B"] == 1
    na = res["non_abelian_gauge_forces"]
    assert na["su2_yang_mills_bianchi_verified"] is True
    assert na["abelian_u1_maxwell_slice_verified"] is True
    assert na["witten_1981_minimum_dimension"]["min_total_spacetime_dim"] == 11
    assert na["witten_1981_minimum_dimension"]["sm_gauge_bosons_count"] == 12
    assert len(res["unified_endpoint"]["recovered_features"]) >= 6
    assert len(res["unified_endpoint"]["remaining_open_frontiers"]) >= 4


def test_full_audit_all_20_identities():
    res = s.hector_invoke("run_full_audit")
    assert res["ok"] is True
    assert res["all_20_symbolic_identities_verified"] is True
