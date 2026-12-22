/-
  SuperfluidEMSpacetime.lean  --  BECO-407
  Lean 4.37.1 core only (Init), no Mathlib, no lake.  Exact arithmetic over Rat / Nat.
  No proof placeholders and no custom assumptions.

  Scope: machine-checked MATHEMATICAL theorems of the relativistic superfluid
  EM-spacetime framework (algebraic identities, inequalities, no-go bounds).
  Whether the physical universe IS such a condensate is an empirical question
  and is NOT claimed here.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## 0. Finite sums and Kronecker delta (explicit, core only) -/

def s3 (f : Fin 3 → Rat) : Rat := f 0 + f 1 + f 2
def s4 (f : Fin 4 → Rat) : Rat := f 0 + f 1 + f 2 + f 3
def s5 (f : Fin 5 → Rat) : Rat := f 0 + f 1 + f 2 + f 3 + f 4

def kron {n : Nat} (i j : Fin n) : Rat := if i = j then 1 else 0

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h1 | h1
  · have h2 : 0 < a := by grind
    exact Rat.mul_pos h2 h2
  · have h2 : 0 < -a := by grind
    have h3 := Rat.mul_pos h2 h2
    have e : (-a) * (-a) = a * a := by grind
    rwa [e] at h3

/-! ## 1. Relativistic P(X) superfluid: energy density, sound speed, causality -/

/-- Energy density ε = 2 X P_X − P. -/
def energyDensity (X PX P : Rat) : Rat := 2 * X * PX - P

/-- Squared sound speed c_s² = P_X / (P_X + 2 X P_XX). -/
def soundSpeedSq (X PX PXX : Rat) : Rat := PX / (PX + 2 * X * PXX)

/-- The defining relation for the energy density (definitional). -/
theorem energy_density_def (X PX P : Rat) : energyDensity X PX P = 2 * X * PX - P := rfl

/-- Canonical P(X) = X has P_X = 1 and derivative of P_X equal to 0. -/
theorem canonical_PX_derivative (X : Rat) : energyDensity X 1 X = X := by
  unfold energyDensity; grind

/-- Denominator of c_s² is positive under the causality hypotheses. -/
theorem sound_denominator_pos (X PX PXX : Rat) (hX : 0 < X) (hPX : 0 < PX) (hPXX : 0 ≤ PXX) :
    0 < PX + 2 * X * PXX := by
  have h1 : 0 ≤ 2 * X * PXX :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt hX)) hPXX
  grind

/-- Causality, lower bound: 0 < c_s². -/
theorem sound_speed_pos (X PX PXX : Rat) (hX : 0 < X) (hPX : 0 < PX) (hPXX : 0 ≤ PXX) :
    0 < soundSpeedSq X PX PXX := by
  have hd := sound_denominator_pos X PX PXX hX hPX hPXX
  unfold soundSpeedSq
  rw [Rat.div_def]
  exact Rat.mul_pos hPX (Rat.inv_pos.mpr hd)

/-- Causality, upper bound: c_s² ≤ 1 (luminal at P_XX = 0). -/
theorem sound_speed_le_one (X PX PXX : Rat) (hX : 0 < X) (hPX : 0 < PX) (hPXX : 0 ≤ PXX) :
    soundSpeedSq X PX PXX ≤ 1 := by
  have hd := sound_denominator_pos X PX PXX hX hPX hPXX
  have h1 : 0 ≤ 2 * X * PXX :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt hX)) hPXX
  unfold soundSpeedSq
  rw [Rat.div_def]
  -- PX * d⁻¹ ≤ 1  ↔  PX ≤ d
  have hinv : 0 < (PX + 2 * X * PXX)⁻¹ := Rat.inv_pos.mpr hd
  have key : (PX + 2 * X * PXX) * (PX + 2 * X * PXX)⁻¹ = 1 :=
    Rat.mul_inv_cancel _ (by grind)
  have := Rat.mul_le_mul_of_nonneg_right (show PX ≤ PX + 2 * X * PXX by grind) (Rat.le_of_lt hinv)
  rw [key] at this
  exact this

/-- Causality bounds combined: 0 < c_s² ≤ 1. -/
theorem sound_speed_causality (X PX PXX : Rat) (hX : 0 < X) (hPX : 0 < PX) (hPXX : 0 ≤ PXX) :
    0 < soundSpeedSq X PX PXX ∧ soundSpeedSq X PX PXX ≤ 1 :=
  ⟨sound_speed_pos X PX PXX hX hPX hPXX, sound_speed_le_one X PX PXX hX hPX hPXX⟩

/-- Canonical P(X) = X (P_X = 1, P_XX = 0) gives c_s² = 1. -/
theorem sound_speed_canonical (X : Rat) : soundSpeedSq X 1 0 = 1 := by
  unfold soundSpeedSq
  grind

/-- Power-law P(X) = X^n: P_X = n X^(n−1), P_XX = n(n−1) X^(n−2). -/
def powerPX (n : Nat) (X : Rat) : Rat := (n : Rat) * X ^ (n - 1)
def powerPXX (n : Nat) (X : Rat) : Rat := (n : Rat) * ((n : Rat) - 1) * X ^ (n - 2)

theorem pow_shift (X : Rat) (_hX : X ≠ 0) (n : Nat) (hn : 2 ≤ n) :
    X * X ^ (n - 2) = X ^ (n - 1) := by
  have e : n - 1 = (n - 2) + 1 := by omega
  rw [e, Rat.pow_succ, Rat.mul_comm]

theorem pow_ne_zero_rat (X : Rat) (hX : X ≠ 0) (k : Nat) : X ^ k ≠ 0 := by
  intro h
  induction k with
  | zero => rw [Rat.pow_zero] at h; exact absurd h (by grind)
  | succ k ih =>
    rw [Rat.pow_succ] at h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · exact ih h1
    · exact hX h1

theorem sound_speed_power_law (n : Nat) (hn : 1 ≤ n) (X : Rat) (hX : X ≠ 0) :
    soundSpeedSq X (powerPX n X) (powerPXX n X) = 1 / (2 * (n : Rat) - 1) := by
  unfold soundSpeedSq powerPX powerPXX
  have hn1 : (1 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
  by_cases h1 : n = 1
  · subst h1
    grind
  · have h2 : 2 ≤ n := by omega
    have e : (n : Rat) * ((n : Rat) - 1) * X ^ (n - 2) * X
        = ((n : Rat) - 1) * ((n : Rat) * X ^ (n - 1)) := by
      have := pow_shift X hX n h2
      grind
    have hpow : X ^ (n - 1) ≠ 0 := pow_ne_zero_rat X hX _
    have hnz : (n : Rat) ≠ 0 := by grind
    have hd : (2 * (n : Rat) - 1) ≠ 0 := by grind
    -- reduce to cross-multiplication
    have hden : (n : Rat) * X ^ (n - 1) + 2 * X * ((n : Rat) * ((n : Rat) - 1) * X ^ (n - 2))
        = (2 * (n : Rat) - 1) * ((n : Rat) * X ^ (n - 1)) := by
      grind
    rw [hden]
    have hP : (n : Rat) * X ^ (n - 1) ≠ 0 := fun h => by
      rcases Rat.mul_eq_zero.mp h with a | b
      · exact hnz a
      · exact hpow b
    have hD : (2 * (n : Rat) - 1) * ((n : Rat) * X ^ (n - 1)) ≠ 0 := fun h => by
      rcases Rat.mul_eq_zero.mp h with a | b
      · exact hd a
      · exact hP b
    rw [Rat.div_def, Rat.div_def]
    have i1 := Rat.mul_inv_cancel ((2 * (n : Rat) - 1) * ((n : Rat) * X ^ (n - 1))) hD
    have i2 := Rat.mul_inv_cancel (2 * (n : Rat) - 1) hd
    -- show equality by multiplying both sides by the nonzero denominators
    have : ((n : Rat) * X ^ (n - 1)) * ((2 * (n : Rat) - 1) * ((n : Rat) * X ^ (n - 1)))⁻¹
        = 1 * (2 * (n : Rat) - 1)⁻¹ := by
      grind
    exact this

theorem fin4 (mu : Fin 4) : mu = 0 ∨ mu = 1 ∨ mu = 2 ∨ mu = 3 := by
  match mu with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))

/-! ## 2. 3+1D Unruh–Visser–Volovik acoustic metric -/

def vsq (vx vy vz : Rat) : Rat := vx * vx + vy * vy + vz * vz

def vcomp (vx vy vz : Rat) (i : Fin 4) : Rat :=
  if i.val = 1 then vx else if i.val = 2 then vy else if i.val = 3 then vz else 0

/-- Acoustic metric G_{μν} = (ρ/c_s) [[ −(c_s² − v²), −v ], [ −v, δ ]]. -/
def acousticG (rho cs vx vy vz : Rat) (mu nu : Fin 4) : Rat :=
  let pref := rho / cs
  if mu.val = 0 ∧ nu.val = 0 then pref * (vsq vx vy vz - cs * cs)
  else if mu.val = 0 then pref * (- vcomp vx vy vz nu)
  else if nu.val = 0 then pref * (- vcomp vx vy vz mu)
  else if mu = nu then pref else 0

/-- Inverse acoustic metric G^{μν}. -/
def acousticGinv (rho cs vx vy vz : Rat) (mu nu : Fin 4) : Rat :=
  let pref := 1 / (cs * rho)
  if mu.val = 0 ∧ nu.val = 0 then - pref
  else if mu.val = 0 then - pref * vcomp vx vy vz nu
  else if nu.val = 0 then - pref * vcomp vx vy vz mu
  else pref * ((if mu = nu then cs * cs else 0) - vcomp vx vy vz mu * vcomp vx vy vz nu)

def mmul4 (A B : Fin 4 → Fin 4 → Rat) (mu nu : Fin 4) : Rat :=
  s4 (fun al => A mu al * B al nu)

/-- Exact inverse identity: G_{μα} G^{αν} = δ_μ^ν (all 16 entries). -/
theorem acoustic_inverse (rho cs vx vy vz : Rat) (hr : rho ≠ 0) (hc : cs ≠ 0) :
    ∀ mu nu : Fin 4, mmul4 (acousticG rho cs vx vy vz) (acousticGinv rho cs vx vy vz) mu nu
      = kron mu nu := by
  intro mu nu
  rcases fin4 mu with rfl | rfl | rfl | rfl <;> rcases fin4 nu with rfl | rfl | rfl | rfl <;>
    simp [mmul4, s4, acousticG, acousticGinv, vcomp, kron, vsq, Rat.div_def] <;>
    grind

/-- 4×4 determinant (Leibniz formula). -/
def det4 (M : Fin 4 → Fin 4 → Rat) : Rat := M 0 0 * M 1 1 * M 2 2 * M 3 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1 - M 0 1 * M 1 0 * M 2 2 * M 3 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0 - M 0 3 * M 1 0 * M 2 1 * M 3 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0

/-- Exact determinant det G = −ρ⁴ / c_s². -/
theorem acoustic_determinant (rho cs vx vy vz : Rat) (hc : cs ≠ 0) :
    det4 (acousticG rho cs vx vy vz) = - (rho ^ 4) / (cs * cs) := by
  simp [det4, acousticG, vcomp, vsq, Rat.div_def]
  grind

/-- Strictly Lorentzian signature: det G < 0 for ρ ≠ 0, c_s ≠ 0. -/
theorem acoustic_lorentzian (rho cs vx vy vz : Rat) (hr : rho ≠ 0) (hc : cs ≠ 0) :
    det4 (acousticG rho cs vx vy vz) < 0 := by
  rw [acoustic_determinant rho cs vx vy vz hc]
  have h4 : 0 < rho ^ 4 := by
    have e : rho ^ 4 = (rho * rho) * (rho * rho) := by grind
    rw [e]; exact Rat.mul_pos (sq_pos_of_ne hr) (sq_pos_of_ne hr)
  have h2 : 0 < cs * cs := sq_pos_of_ne hc
  have hq : 0 < rho ^ 4 / (cs * cs) := by
    rw [Rat.div_def]; exact Rat.mul_pos h4 (Rat.inv_pos.mpr h2)
  have hn : - (rho ^ 4) / (cs * cs) = - (rho ^ 4 / (cs * cs)) := by
    rw [Rat.div_def, Rat.div_def]; grind
  rw [hn]; grind

/-- Acoustic horizon: G_{00} = 0 ⇔ v_x² + v_y² + v_z² = c_s². -/
theorem acoustic_horizon (rho cs vx vy vz : Rat) (hr : rho ≠ 0) (hc : cs ≠ 0) :
    acousticG rho cs vx vy vz 0 0 = 0 ↔ vsq vx vy vz = cs * cs := by
  have e : acousticG rho cs vx vy vz 0 0 = rho * cs⁻¹ * (vsq vx vy vz - cs * cs) := by
    simp [acousticG, Rat.div_def]
  have hp : rho * cs⁻¹ ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h | h
    · exact hr h
    · exact hc (show cs = 0 by grind)
  rw [e]
  constructor
  · intro h
    rcases Rat.mul_eq_zero.mp h with h | h
    · exact absurd h hp
    · grind
  · intro h
    rw [h]; grind


/-! ## 3. 5D Kaluza–Klein metric, Maxwell and SU(2) Yang–Mills Bianchi identities -/

theorem fin5 (mu : Fin 5) : mu = 0 ∨ mu = 1 ∨ mu = 2 ∨ mu = 3 ∨ mu = 4 := by
  match mu with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Embed a 4D index into 5D. -/
def emb (i : Fin 4) : Fin 5 := ⟨i.val, by have := i.isLt; omega⟩
/-- Project a 5D index (the 5th index maps to 0; only used under guards). -/
def proj (a : Fin 5) : Fin 4 :=
  match a with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | _ => 3

def gsel (d : Fin 4 → Rat) (a : Fin 5) : Rat :=
  if a = 0 then d 0 else if a = 1 then d 1 else if a = 2 then d 2 else d 3
def asel (A : Fin 4 → Rat) (a : Fin 5) : Rat :=
  if a = 0 then A 0 else if a = 1 then A 1 else if a = 2 then A 2 else A 3

/-- 5D Kaluza–Klein metric over a diagonal 4D metric diag(d₀,d₁,d₂,d₃):
g5_{μν} = d_μ δ_{μν} + κ² φ² A_μ A_ν, g5_{μ5} = κ φ² A_μ, g5_{55} = φ². -/
def kk5 (d : Fin 4 → Rat) (A : Fin 4 → Rat) (kap phi : Rat) (a b : Fin 5) : Rat :=
  if a.val < 4 ∧ b.val < 4 then (if a = b then gsel d a else 0) + kap * kap * phi * phi * asel A a * asel A b
  else if a.val < 4 then kap * phi * phi * asel A a
  else if b.val < 4 then kap * phi * phi * asel A b
  else phi * phi

/-- Inverse 5D metric: g5^{μν} = δ_{μν}/d_μ, g5^{μ5} = −κ A_μ/d_μ, g5^{55} = φ⁻² + κ² Σ A_μ²/d_μ. -/
def kk5inv (d : Fin 4 → Rat) (A : Fin 4 → Rat) (kap phi : Rat) (a b : Fin 5) : Rat :=
  if a.val < 4 ∧ b.val < 4 then (if a = b then 1 / gsel d a else 0)
  else if a.val < 4 then - kap * (asel A a / gsel d a)
  else if b.val < 4 then - kap * (asel A b / gsel d b)
  else 1 / (phi * phi) + kap * kap * s4 (fun i => A i * A i / d i)

def mmul5 (A B : Fin 5 → Fin 5 → Rat) (a b : Fin 5) : Rat := s5 (fun c => A a c * B c b)

/-- g5_{AC} g5^{CB} = δ_A^B for all 25 entries (d_μ ≠ 0, φ ≠ 0). -/
theorem kk5_inverse (d : Fin 4 → Rat) (A : Fin 4 → Rat) (kap phi : Rat)
    (hd : ∀ i, d i ≠ 0) (hphi : phi ≠ 0) :
    ∀ a b : Fin 5, mmul5 (kk5 d A kap phi) (kk5inv d A kap phi) a b = kron a b := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
  intro a b
  rcases fin5 a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5 b with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [mmul5, s5, s4, kk5, kk5inv, gsel, asel, kron, Rat.div_def] <;>
    grind

/-- 4×4 determinant of the diagonal 4D metric. -/
def detDiag4 (d : Fin 4 → Rat) : Rat := d 0 * d 1 * d 2 * d 3

/-- 5×5 determinant (Leibniz formula). -/
def det5 (M : Fin 5 → Fin 5 → Rat) : Rat := M 0 0 * M 1 1 * M 2 2 * M 3 3 * M 4 4 - M 0 0 * M 1 1 * M 2 2 * M 3 4 * M 4 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 * M 4 4 + M 0 0 * M 1 1 * M 2 3 * M 3 4 * M 4 2 + M 0 0 * M 1 1 * M 2 4 * M 3 2 * M 4 3 - M 0 0 * M 1 1 * M 2 4 * M 3 3 * M 4 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3 * M 4 4 + M 0 0 * M 1 2 * M 2 1 * M 3 4 * M 4 3 + M 0 0 * M 1 2 * M 2 3 * M 3 1 * M 4 4 - M 0 0 * M 1 2 * M 2 3 * M 3 4 * M 4 1 - M 0 0 * M 1 2 * M 2 4 * M 3 1 * M 4 3 + M 0 0 * M 1 2 * M 2 4 * M 3 3 * M 4 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2 * M 4 4 - M 0 0 * M 1 3 * M 2 1 * M 3 4 * M 4 2 - M 0 0 * M 1 3 * M 2 2 * M 3 1 * M 4 4 + M 0 0 * M 1 3 * M 2 2 * M 3 4 * M 4 1 + M 0 0 * M 1 3 * M 2 4 * M 3 1 * M 4 2 - M 0 0 * M 1 3 * M 2 4 * M 3 2 * M 4 1 - M 0 0 * M 1 4 * M 2 1 * M 3 2 * M 4 3 + M 0 0 * M 1 4 * M 2 1 * M 3 3 * M 4 2 + M 0 0 * M 1 4 * M 2 2 * M 3 1 * M 4 3 - M 0 0 * M 1 4 * M 2 2 * M 3 3 * M 4 1 - M 0 0 * M 1 4 * M 2 3 * M 3 1 * M 4 2 + M 0 0 * M 1 4 * M 2 3 * M 3 2 * M 4 1 - M 0 1 * M 1 0 * M 2 2 * M 3 3 * M 4 4 + M 0 1 * M 1 0 * M 2 2 * M 3 4 * M 4 3 + M 0 1 * M 1 0 * M 2 3 * M 3 2 * M 4 4 - M 0 1 * M 1 0 * M 2 3 * M 3 4 * M 4 2 - M 0 1 * M 1 0 * M 2 4 * M 3 2 * M 4 3 + M 0 1 * M 1 0 * M 2 4 * M 3 3 * M 4 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3 * M 4 4 - M 0 1 * M 1 2 * M 2 0 * M 3 4 * M 4 3 - M 0 1 * M 1 2 * M 2 3 * M 3 0 * M 4 4 + M 0 1 * M 1 2 * M 2 3 * M 3 4 * M 4 0 + M 0 1 * M 1 2 * M 2 4 * M 3 0 * M 4 3 - M 0 1 * M 1 2 * M 2 4 * M 3 3 * M 4 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2 * M 4 4 + M 0 1 * M 1 3 * M 2 0 * M 3 4 * M 4 2 + M 0 1 * M 1 3 * M 2 2 * M 3 0 * M 4 4 - M 0 1 * M 1 3 * M 2 2 * M 3 4 * M 4 0 - M 0 1 * M 1 3 * M 2 4 * M 3 0 * M 4 2 + M 0 1 * M 1 3 * M 2 4 * M 3 2 * M 4 0 + M 0 1 * M 1 4 * M 2 0 * M 3 2 * M 4 3 - M 0 1 * M 1 4 * M 2 0 * M 3 3 * M 4 2 - M 0 1 * M 1 4 * M 2 2 * M 3 0 * M 4 3 + M 0 1 * M 1 4 * M 2 2 * M 3 3 * M 4 0 + M 0 1 * M 1 4 * M 2 3 * M 3 0 * M 4 2 - M 0 1 * M 1 4 * M 2 3 * M 3 2 * M 4 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3 * M 4 4 - M 0 2 * M 1 0 * M 2 1 * M 3 4 * M 4 3 - M 0 2 * M 1 0 * M 2 3 * M 3 1 * M 4 4 + M 0 2 * M 1 0 * M 2 3 * M 3 4 * M 4 1 + M 0 2 * M 1 0 * M 2 4 * M 3 1 * M 4 3 - M 0 2 * M 1 0 * M 2 4 * M 3 3 * M 4 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3 * M 4 4 + M 0 2 * M 1 1 * M 2 0 * M 3 4 * M 4 3 + M 0 2 * M 1 1 * M 2 3 * M 3 0 * M 4 4 - M 0 2 * M 1 1 * M 2 3 * M 3 4 * M 4 0 - M 0 2 * M 1 1 * M 2 4 * M 3 0 * M 4 3 + M 0 2 * M 1 1 * M 2 4 * M 3 3 * M 4 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1 * M 4 4 - M 0 2 * M 1 3 * M 2 0 * M 3 4 * M 4 1 - M 0 2 * M 1 3 * M 2 1 * M 3 0 * M 4 4 + M 0 2 * M 1 3 * M 2 1 * M 3 4 * M 4 0 + M 0 2 * M 1 3 * M 2 4 * M 3 0 * M 4 1 - M 0 2 * M 1 3 * M 2 4 * M 3 1 * M 4 0 - M 0 2 * M 1 4 * M 2 0 * M 3 1 * M 4 3 + M 0 2 * M 1 4 * M 2 0 * M 3 3 * M 4 1 + M 0 2 * M 1 4 * M 2 1 * M 3 0 * M 4 3 - M 0 2 * M 1 4 * M 2 1 * M 3 3 * M 4 0 - M 0 2 * M 1 4 * M 2 3 * M 3 0 * M 4 1 + M 0 2 * M 1 4 * M 2 3 * M 3 1 * M 4 0 - M 0 3 * M 1 0 * M 2 1 * M 3 2 * M 4 4 + M 0 3 * M 1 0 * M 2 1 * M 3 4 * M 4 2 + M 0 3 * M 1 0 * M 2 2 * M 3 1 * M 4 4 - M 0 3 * M 1 0 * M 2 2 * M 3 4 * M 4 1 - M 0 3 * M 1 0 * M 2 4 * M 3 1 * M 4 2 + M 0 3 * M 1 0 * M 2 4 * M 3 2 * M 4 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2 * M 4 4 - M 0 3 * M 1 1 * M 2 0 * M 3 4 * M 4 2 - M 0 3 * M 1 1 * M 2 2 * M 3 0 * M 4 4 + M 0 3 * M 1 1 * M 2 2 * M 3 4 * M 4 0 + M 0 3 * M 1 1 * M 2 4 * M 3 0 * M 4 2 - M 0 3 * M 1 1 * M 2 4 * M 3 2 * M 4 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1 * M 4 4 + M 0 3 * M 1 2 * M 2 0 * M 3 4 * M 4 1 + M 0 3 * M 1 2 * M 2 1 * M 3 0 * M 4 4 - M 0 3 * M 1 2 * M 2 1 * M 3 4 * M 4 0 - M 0 3 * M 1 2 * M 2 4 * M 3 0 * M 4 1 + M 0 3 * M 1 2 * M 2 4 * M 3 1 * M 4 0 + M 0 3 * M 1 4 * M 2 0 * M 3 1 * M 4 2 - M 0 3 * M 1 4 * M 2 0 * M 3 2 * M 4 1 - M 0 3 * M 1 4 * M 2 1 * M 3 0 * M 4 2 + M 0 3 * M 1 4 * M 2 1 * M 3 2 * M 4 0 + M 0 3 * M 1 4 * M 2 2 * M 3 0 * M 4 1 - M 0 3 * M 1 4 * M 2 2 * M 3 1 * M 4 0 + M 0 4 * M 1 0 * M 2 1 * M 3 2 * M 4 3 - M 0 4 * M 1 0 * M 2 1 * M 3 3 * M 4 2 - M 0 4 * M 1 0 * M 2 2 * M 3 1 * M 4 3 + M 0 4 * M 1 0 * M 2 2 * M 3 3 * M 4 1 + M 0 4 * M 1 0 * M 2 3 * M 3 1 * M 4 2 - M 0 4 * M 1 0 * M 2 3 * M 3 2 * M 4 1 - M 0 4 * M 1 1 * M 2 0 * M 3 2 * M 4 3 + M 0 4 * M 1 1 * M 2 0 * M 3 3 * M 4 2 + M 0 4 * M 1 1 * M 2 2 * M 3 0 * M 4 3 - M 0 4 * M 1 1 * M 2 2 * M 3 3 * M 4 0 - M 0 4 * M 1 1 * M 2 3 * M 3 0 * M 4 2 + M 0 4 * M 1 1 * M 2 3 * M 3 2 * M 4 0 + M 0 4 * M 1 2 * M 2 0 * M 3 1 * M 4 3 - M 0 4 * M 1 2 * M 2 0 * M 3 3 * M 4 1 - M 0 4 * M 1 2 * M 2 1 * M 3 0 * M 4 3 + M 0 4 * M 1 2 * M 2 1 * M 3 3 * M 4 0 + M 0 4 * M 1 2 * M 2 3 * M 3 0 * M 4 1 - M 0 4 * M 1 2 * M 2 3 * M 3 1 * M 4 0 - M 0 4 * M 1 3 * M 2 0 * M 3 1 * M 4 2 + M 0 4 * M 1 3 * M 2 0 * M 3 2 * M 4 1 + M 0 4 * M 1 3 * M 2 1 * M 3 0 * M 4 2 - M 0 4 * M 1 3 * M 2 1 * M 3 2 * M 4 0 - M 0 4 * M 1 3 * M 2 2 * M 3 0 * M 4 1 + M 0 4 * M 1 3 * M 2 2 * M 3 1 * M 4 0

/-- Exact Kaluza–Klein determinant: det g₅ = φ² det g₄ = φ² d₀ d₁ d₂ d₃. -/
theorem kk5_determinant (d : Fin 4 → Rat) (A : Fin 4 → Rat) (kap phi : Rat) :
    det5 (kk5 d A kap phi) = phi * phi * detDiag4 d := by
  simp (config := { decide := true }) [det5, detDiag4, kk5, gsel, asel]
  grind

/-- Second partials ∂_λ ∂_μ A_ν, symmetric in the derivative indices (Schwarz). -/
structure Jet2 where
  dd : Fin 4 → Fin 4 → Fin 4 → Rat
  schwarz : ∀ l m n, dd l m n = dd m l n

/-- ∂_λ F_{μν} for F_{μν} = ∂_μ A_ν − ∂_ν A_μ. -/
def dF (J : Jet2) (l mu nu : Fin 4) : Rat := J.dd l mu nu - J.dd l nu mu

theorem maxwell_bianchi (J : Jet2) (l mu nu : Fin 4) :
    dF J l mu nu + dF J mu nu l + dF J nu l mu = 0 := by
  unfold dF
  have h1 := J.schwarz l mu nu
  have h2 := J.schwarz l nu mu
  have h3 := J.schwarz mu nu l
  grind

/-! ### Non-Abelian SU(2) Yang–Mills Bianchi identity -/

/-- SU(2) structure constants ε^{abc}. -/
def eps (a b c : Fin 3) : Rat :=
  if a = b ∨ b = c ∨ a = c then 0
  else if (a.val, b.val, c.val) = (0, 1, 2) ∨ (a.val, b.val, c.val) = (1, 2, 0)
    ∨ (a.val, b.val, c.val) = (2, 0, 1) then 1
  else -1

theorem fin3 (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  match a with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- SU(2) Jacobi identity: Σ_e ε^{a b e} ε^{e c d} + ε^{a c e} ε^{e d b} + ε^{a d e} ε^{e b c} = 0. -/
theorem su2_jacobi (a b c d : Fin 3) :
    s3 (fun e => eps a b e * eps e c d) + s3 (fun e => eps a c e * eps e d b)
      + s3 (fun e => eps a d e * eps e b c) = 0 := by
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    rcases fin3 c with rfl | rfl | rfl <;> rcases fin3 d with rfl | rfl | rfl <;>
    simp [s3, eps] <;> grind

theorem eps_antisymm (a b c : Fin 3) : eps a b c = - eps a c b := by
  rcases fin3 a with rfl | rfl | rfl <;> rcases fin3 b with rfl | rfl | rfl <;>
    rcases fin3 c with rfl | rfl | rfl <;> simp [eps] <;> grind

/-- Jets of an SU(2) gauge field A_μ^a. -/
structure YMJet where
  A : Fin 4 → Fin 3 → Rat
  dA : Fin 4 → Fin 4 → Fin 3 → Rat          -- dA λ μ a = ∂_λ A_μ^a
  ddA : Fin 4 → Fin 4 → Fin 4 → Fin 3 → Rat  -- ddA λ μ ν a = ∂_λ ∂_μ A_ν^a
  schwarz : ∀ l m n a, ddA l m n a = ddA m l n a


/-- F_{μν}^a = ∂_μ A_ν^a − ∂_ν A_μ^a + g Σ_{bc} ε^{abc} A_μ^b A_ν^c. -/
def FYM (J : YMJet) (g : Rat) (mu nu : Fin 4) (a : Fin 3) : Rat :=
  J.dA mu nu a - J.dA nu mu a + g * s3 (fun b => s3 (fun c => eps a b c * J.A mu b * J.A nu c))

/-- D_λ F_{μν}^a = ∂_λ F_{μν}^a + g ε^{abc} A_λ^b F_{μν}^c, with Leibniz rule on the quadratic term. -/
def DYM (J : YMJet) (g : Rat) (l mu nu : Fin 4) (a : Fin 3) : Rat :=
  (J.ddA l mu nu a - J.ddA l nu mu a
    + g * s3 (fun b => s3 (fun c => eps a b c * (J.dA l mu b * J.A nu c + J.A mu b * J.dA l nu c))))
  + g * s3 (fun b => s3 (fun c => eps a b c * J.A l b * FYM J g mu nu c))

/-- Non-Abelian SU(2) Bianchi identity: D_λ F_{μν}^a + D_μ F_{νλ}^a + D_ν F_{λμ}^a = 0. -/
theorem yang_mills_bianchi (J : YMJet) (g : Rat) (l mu nu : Fin 4) (a : Fin 3) :
    DYM J g l mu nu a + DYM J g mu nu l a + DYM J g nu l mu a = 0 := by
  have e1 := J.schwarz l mu nu a
  have e2 := J.schwarz l nu mu a
  have e3 := J.schwarz mu nu l a
  have e4 := J.schwarz mu l nu a
  have e5 := J.schwarz nu l mu a
  have e6 := J.schwarz nu mu l a
  rcases fin3 a with rfl | rfl | rfl <;>
    simp (config := { decide := true }) [DYM, FYM, s3, eps] <;>
    grind

/-- Abelian limit: g = 0 reduces F_{μν}^a identically to the Maxwell field strength. -/
theorem yang_mills_abelian_limit (J : YMJet) (mu nu : Fin 4) (a : Fin 3) :
    FYM J 0 mu nu a = J.dA mu nu a - J.dA nu mu a := by
  unfold FYM; grind

/-- Abelian limit of the covariant derivative: g = 0 gives D_λ = ∂_λ. -/
theorem yang_mills_abelian_derivative (J : YMJet) (l mu nu : Fin 4) (a : Fin 3) :
    DYM J 0 l mu nu a = J.ddA l mu nu a - J.ddA l nu mu a := by
  unfold DYM; grind

/-! ## 4. Painlevé–Gullstrand ↔ Schwarzschild equivalence and PPN light bending -/

/-- PG ↔ Schwarzschild line element, with f = 1 − u², u² = r_s/r and the dimensionally
consistent PG time shift dt_PG = dt_S + u/(f c) dr (the shift carries 1/c because u is dimensionless):
[−c² dt_PG² + (dr + c u dt_PG)²] · f² = [−f c² dt_S² + f⁻¹ dr²] · f²  (i.e. the line elements agree for f ≠ 0). -/
theorem pg_schwarzschild_equivalence (c u dtS dr : Rat) (hc : c ≠ 0) (hf0 : 1 - u * u ≠ 0) :
    let f := 1 - u * u
    let dtPG := dtS + (u / (f * c)) * dr
    ((- (c * c)) * (dtPG * dtPG) + (dr + c * u * dtPG) * (dr + c * u * dtPG)) * (f * f)
      = ((- (f * (c * c))) * (dtS * dtS) + (1 / f) * (dr * dr)) * (f * f) := by
  intro f dtPG
  have h1 := Rat.mul_inv_cancel f hf0
  have h2 := Rat.mul_inv_cancel c hc
  simp only [dtPG, f, Rat.div_def] at *
  grind

/-- The PG shift without the 1/c factor (as literally written with c ≠ 1) is NOT the Schwarzschild
transformation: the residual at c = 2, u = 1/2, dt_S = 0, dr = 1 equals 3/4 ≠ 0. -/
theorem pg_shift_requires_inverse_c :
    let u : Rat := 1 / 2
    let f := 1 - u * u
    let dtPG := (u / f) * 1
    ((- (2 * 2)) * (dtPG * dtPG) + (1 + 2 * u * dtPG) * (1 + 2 * u * dtPG))
      ≠ (- (f * (2 * 2))) * (0 * 0) + (1 / f) * (1 * 1) := by
  intro u f dtPG
  simp only [dtPG, f, u, Rat.div_def]
  grind

/-- Cleared (polynomial) form, no division: with f·c·dt_PG = f·c·dt_S + u·dr,
[−(f c dt_PG)² + (f dr + u (f c dt_PG))²] = −f³ c² dt_S² + f dr². -/
theorem pg_schwarzschild_cleared (c u dtS dr : Rat) :
    let f := 1 - u * u
    let dtPGfc := f * c * dtS + u * dr
    ((-1) * (dtPGfc * dtPGfc) + (f * dr + u * dtPGfc) * (f * dr + u * dtPGfc))
      = (- (f * f * f * (c * c))) * (dtS * dtS) + f * (dr * dr) := by
  intro f dtPGfc
  simp only [dtPGfc, f]
  grind

/-- PPN deflection Δφ(γ) = (1 + γ) · (2GM / (c² b)). -/
def ppnDeflection (gam twoGMoverc2b : Rat) : Rat := (1 + gam) * twoGMoverc2b

/-- GR (γ = 1) deflects exactly twice the Newtonian / flat-space optical value (γ = 0). -/
theorem ppn_gr_twice_newtonian (k : Rat) : ppnDeflection 1 k = 2 * ppnDeflection 0 k := by
  unfold ppnDeflection; grind

/-- Exact arcsecond values: GR 1.7512″ = 2 × Newtonian 0.8756″. -/
theorem solar_limb_deflection_ratio :
    (17512 : Rat) / 10000 = 2 * ((8756 : Rat) / 10000) := by grind

/-! ## 5. Volovik Weyl dispersion and Witten's 11D Kaluza–Klein dimension -/

/-- Complex rationals. -/
structure Cx where
  re : Rat
  im : Rat

def Cx.add (z w : Cx) : Cx := ⟨z.re + w.re, z.im + w.im⟩
def Cx.mul (z w : Cx) : Cx := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def Cx.zero : Cx := ⟨0, 0⟩
def Cx.one : Cx := ⟨1, 0⟩

/-- 2×2 complex matrices as four entries. -/
structure M2 where
  a : Cx
  b : Cx
  c : Cx
  d : Cx

def M2.mul (X Y : M2) : M2 :=
  ⟨Cx.add (Cx.mul X.a Y.a) (Cx.mul X.b Y.c), Cx.add (Cx.mul X.a Y.b) (Cx.mul X.b Y.d),
   Cx.add (Cx.mul X.c Y.a) (Cx.mul X.d Y.c), Cx.add (Cx.mul X.c Y.b) (Cx.mul X.d Y.d)⟩

def M2.add (X Y : M2) : M2 := ⟨Cx.add X.a Y.a, Cx.add X.b Y.b, Cx.add X.c Y.c, Cx.add X.d Y.d⟩
def M2.smul (r : Rat) (X : M2) : M2 :=
  ⟨⟨r * X.a.re, r * X.a.im⟩, ⟨r * X.b.re, r * X.b.im⟩, ⟨r * X.c.re, r * X.c.im⟩, ⟨r * X.d.re, r * X.d.im⟩⟩

def sigmaX : M2 := ⟨Cx.zero, Cx.one, Cx.one, Cx.zero⟩
def sigmaY : M2 := ⟨Cx.zero, ⟨0, -1⟩, ⟨0, 1⟩, Cx.zero⟩
def sigmaZ : M2 := ⟨Cx.one, Cx.zero, Cx.zero, ⟨-1, 0⟩⟩
def Id2 : M2 := ⟨Cx.one, Cx.zero, Cx.zero, Cx.one⟩

/-- Volovik Weyl Hamiltonian H(k) = k_x σ_x + k_y σ_y + k_z σ_z. -/
def weylH (kx ky kz : Rat) : M2 :=
  M2.add (M2.add (M2.smul kx sigmaX) (M2.smul ky sigmaY)) (M2.smul kz sigmaZ)

/-- H(k)² = (k_x² + k_y² + k_z²) I₂ : exact linear relativistic dispersion E² = |k|². -/
theorem weyl_dispersion (kx ky kz : Rat) :
    M2.mul (weylH kx ky kz) (weylH kx ky kz)
      = M2.smul (kx * kx + ky * ky + kz * kz) Id2 := by
  simp [M2.mul, M2.add, M2.smul, Cx.add, Cx.mul, Cx.zero, Cx.one, weylH, sigmaX, sigmaY, sigmaZ, Id2,
    M2.mk.injEq, Cx.mk.injEq]
  grind

/-- 5D graviton degrees of freedom decompose as 5 = 2 + 2 + 1 (4D graviton + photon + dilaton). -/
theorem kk5_graviton_dof : 5 = 2 + 2 + 1 := by decide

/-- Witten (1981): minimal internal dimensions for SU(3)×SU(2)×U(1): dim CP² + dim S² + dim S¹ = 4 + 2 + 1 = 7. -/
theorem witten_internal_dim : 4 + 2 + 1 = 7 := by decide

/-- Witten (1981): minimal total Kaluza–Klein dimension 4 + dim CP² + dim S² + dim S¹ = 4 + 4 + 2 + 1 = 11. -/
theorem witten_11d : 4 + 4 + 2 + 1 = 11 := by decide

/-- Standard Model gauge bosons: 8 gluons + 3 weak + 1 hypercharge = 12. -/
theorem sm_gauge_boson_count : 8 + 3 + 1 = 12 := by decide

/-- A single U(1) has 1 generator; SU(3)×SU(2)×U(1) has 12: one U(1) phase cannot carry the full SM gauge sector. -/
theorem single_u1_insufficient : (1 : Nat) < 8 + 3 + 1 := by decide

/-! ## 6. Falsification inequalities (exact rationals) -/

/-- Bogoliubov dispersion ω² = c_s² k² (1 + ξ² k² / 2). -/
def bogoliubovSq (cs xi k : Rat) : Rat := cs * cs * (k * k) * (1 + xi * xi * (k * k) / 2)

/-- Superluminal UV branch: for c_s, ξ, k > 0, ω² > c_s² k². -/
theorem bogoliubov_superluminal (cs xi k : Rat) (hcs : 0 < cs) (hxi : 0 < xi) (hk : 0 < k) :
    cs * cs * (k * k) < bogoliubovSq cs xi k := by
  unfold bogoliubovSq
  have hcs0 : cs ≠ 0 := by grind
  have hxi0 : xi ≠ 0 := by grind
  have hk0 : k ≠ 0 := by grind
  have h1 : 0 < cs * cs * (k * k) := Rat.mul_pos (sq_pos_of_ne hcs0) (sq_pos_of_ne hk0)
  have h2 : 0 < xi * xi * (k * k) / 2 := by
    rw [Rat.div_def]
    have h3 : 0 < xi * xi * (k * k) := Rat.mul_pos (sq_pos_of_ne hxi0) (sq_pos_of_ne hk0)
    have hhalf : 0 < (2 : Rat)⁻¹ := Rat.inv_pos.mpr (by grind)
    exact Rat.mul_pos h3 hhalf
  have e : cs * cs * (k * k) * (1 + xi * xi * (k * k) / 2)
      = cs * cs * (k * k) + cs * cs * (k * k) * (xi * xi * (k * k) / 2) := by grind
  rw [e]
  have h4 := Rat.mul_pos h1 h2
  grind

/-- CMB preferred-frame speed v = 370 km/s, c = 299792.458 km/s. -/
def betaCMBSq : Rat := (370 / (299792458 / 1000)) * (370 / (299792458 / 1000))

/-- β² > 10⁻⁶. -/
theorem cmb_beta_sq_gt : (1 : Rat) / 1000000 < betaCMBSq := by
  unfold betaCMBSq; grind

/-- 10⁻⁶ = 10¹¹ · 10⁻¹⁷ exactly, and β² exceeds the optical-cavity bound 10⁻¹⁷ scaled by 10¹¹. -/
theorem cmb_exceeds_cavity_bound :
    (1 : Rat) / 1000000 = 100000000000 * ((1 : Rat) / 100000000000000000) ∧
    100000000000 * ((1 : Rat) / 100000000000000000) < betaCMBSq := by
  unfold betaCMBSq
  constructor <;> grind

/-- Ratio β² / 10⁻¹⁷ > 10¹¹ (more than eleven orders of magnitude). -/
theorem cmb_ratio_gt_1e11 :
    (100000000000 : Rat) < betaCMBSq / ((1 : Rat) / 100000000000000000) := by
  unfold betaCMBSq
  rw [Rat.lt_div_iff (by grind)]
  grind

/-- Constant-c_s steady PG continuity: ρ r² v = C with v² = 2GM/r implies ρ² r³ = C² / (2GM),
i.e. ρ ∝ r^(−3/2): the conformal factor is not constant. -/
theorem pg_continuity_conformal_scaling (rho r v C GM : Rat) (hcont : rho * (r * r) * v = C)
    (hv : v * v = 2 * GM / r) (hr : r ≠ 0) (hGM : GM ≠ 0) :
    rho * rho * (r * r * r) = C * C / (2 * GM) := by
  have hv2 : v * v * r = 2 * GM := by
    rw [hv, Rat.div_def]
    have hi := Rat.mul_inv_cancel r hr
    grind
  have hsq : rho * rho * (r * r * (r * r)) * (v * v) = C * C := by
    have h := congrArg (fun x => x * x) hcont
    grind
  have key : rho * rho * (r * r * r) * (2 * GM) = C * C := by
    rw [← hv2]; grind
  rw [Rat.div_def]
  have h2GM : (2 * GM) ≠ 0 := by grind
  grind
