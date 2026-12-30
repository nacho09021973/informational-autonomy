import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-!
Q6, Theorem 1 of `manuscrito/Q6.tex`: the two bounds on the score `X`.
Not formalised here: sharpness of the constants, Section 4, Theorem 3.

From this folder: `lake exe cache get` and then `lake build`.
The last line prints the axioms used. `sorryAx` must not appear.
-/

open Matrix Finset
open scoped ComplexOrder

namespace Q6

set_option linter.unusedSectionVars false

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Normalised trace (real part; the traces used below are real). -/
noncomputable def ntr {m : Type*} [Fintype m] (A : Matrix m m ℂ) : ℝ :=
  (trace A).re / Fintype.card m

/-- An effect: `0 ≤ P ≤ 1`. -/
def IsEffect (P : Matrix d d ℂ) : Prop := P.PosSemidef ∧ (1 - P).PosSemidef

/-- Positive, unital, normalised-trace-preserving linear map. -/
structure IsPUT {k : Type*} [Fintype k] [DecidableEq k]
    (T : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ) : Prop where
  pos : ∀ A, A.PosSemidef → (T A).PosSemidef
  unital : T 1 = 1
  trace_pres : ∀ A, trace (T A) / (Fintype.card k : ℂ) = trace A / (Fintype.card d : ℂ)

lemma IsEffect.sub_sq {P : Matrix d d ℂ} (h : IsEffect P) : (P - P * P).PosSemidef := by
  have h1 := h.2.mul_mul_conjTranspose_same P
  have h2 := h.1.mul_mul_conjTranspose_same (1 - P)
  rw [h.1.isHermitian.eq] at h1
  rw [h.2.isHermitian.eq] at h2
  have e : P - P * P = P * (1 - P) * P + (1 - P) * P * (1 - P) := by noncomm_ring
  rw [e]; exact h1.add h2

/-- Cauchy–Schwarz for a real-valued state and two effects. -/
lemma state_cs (φ : Matrix d d ℂ →ₗ[ℝ] ℝ) (hpos : ∀ A : Matrix d d ℂ, A.PosSemidef → 0 ≤ φ A)
    (h1 : φ 1 = 1) {P M : Matrix d d ℂ} (hP : IsEffect P) (hM : IsEffect M) :
    (φ (P * M + M * P) / 2 - φ P * φ M) ^ 2 ≤ (φ P * φ M) * ((1 - φ P) * (1 - φ M)) := by
  set u := φ P with hu
  set v := φ M with hv
  have hu0 : 0 ≤ u := hpos _ hP.1
  have hv0 : 0 ≤ v := hpos _ hM.1
  have hPP : φ (P * P) ≤ u := by
    have := hpos _ hP.sub_sq; rw [map_sub] at this; linarith
  have hMM : φ (M * M) ≤ v := by
    have := hpos _ hM.sub_sq; rw [map_sub] at this; linarith
  have key : ∀ s : ℝ, 0 ≤ (φ (P * P) - u ^ 2) * (s * s)
      + (φ (P * M + M * P) - 2 * (u * v)) * s + (φ (M * M) - v ^ 2) := by
    intro s
    set C : Matrix d d ℂ := s • P + M - (s * u + v) • (1 : Matrix d d ℂ) with hC
    have hCh : Cᴴ = C := by
      simp [hC, conjTranspose_sub, conjTranspose_add, conjTranspose_smul,
        hP.1.isHermitian.eq, hM.1.isHermitian.eq]
    have h0 : 0 ≤ φ (C * C) := by
      have := posSemidef_conjTranspose_mul_self C
      rw [hCh] at this; exact hpos _ this
    have e : C * C = (s * s) • (P * P) + s • (P * M + M * P) + M * M
        - (2 * (s * u + v)) • (s • P + M) + ((s * u + v) * (s * u + v)) • (1 : Matrix d d ℂ) := by
      simp only [hC, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        Matrix.one_mul, Matrix.mul_one]
      module
    rw [e] at h0
    simp only [map_add, map_sub, map_smul, smul_eq_mul, h1, ← hu, ← hv] at h0
    simp only [map_add]
    nlinarith [h0]
  have hd := discrim_le_zero key
  unfold discrim at hd
  have hA : 0 ≤ φ (P * P) - u ^ 2 := by
    have hCh : (P - u • (1 : Matrix d d ℂ))ᴴ = P - u • (1 : Matrix d d ℂ) := by
      simp [conjTranspose_sub, conjTranspose_smul, hP.1.isHermitian.eq]
    have h0 := posSemidef_conjTranspose_mul_self (P - u • (1 : Matrix d d ℂ))
    rw [hCh] at h0
    have h0 := hpos _ h0
    have e : (P - u • (1 : Matrix d d ℂ)) * (P - u • (1 : Matrix d d ℂ))
        = P * P - (2 * u) • P + (u * u) • (1 : Matrix d d ℂ) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
      module
    rw [e] at h0
    simp only [map_add, map_sub, map_smul, smul_eq_mul, h1, ← hu] at h0
    nlinarith [h0]
  have hv1 : 0 ≤ v - v ^ 2 := by
    have := hpos _ hM.2
    rw [map_sub, h1, ← hv] at this
    nlinarith
  have hprod : (φ (P * P) - u ^ 2) * (φ (M * M) - v ^ 2) ≤ (u - u ^ 2) * (v - v ^ 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) hA).trans
      (mul_le_mul_of_nonneg_right (by linarith) hv1)
  nlinarith [hd, hprod]

/-- Lemma 2 of the manuscript (one map), in squared form. -/
lemma one_map [Nonempty d] {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {T : Matrix d d ℂ →ₗ[ℂ] Matrix k k ℂ} (hT : IsPUT T)
    {P M : Matrix d d ℂ} (hP : IsEffect P) (hM : IsEffect M) :
    0 ≤ ntr (T P * T M) ∧ 0 ≤ 1 - ntr P - ntr M + ntr (T P * T M) ∧
    (ntr (P * M) - ntr (T P * T M)) ^ 2 ≤
      ntr (T P * T M) * (1 - ntr P - ntr M + ntr (T P * T M)) := by
  have hH : (T P).IsHermitian := (hT.pos _ hP.1).isHermitian
  set U : Matrix k k ℂ := (hH.eigenvectorUnitary : Matrix k k ℂ) with hU
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [hU, star_eq_conjTranspose] using this
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  let φ : k → (Matrix d d ℂ →ₗ[ℝ] ℝ) := fun j =>
    { toFun := fun B => ((Uᴴ * T B * U) j j).re
      map_add' := by intro A B; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro r A
        have : T (r • A) = (r : ℂ) • T A := by
          rw [← map_smul]; congr 1
        simp [this] }
  have φdef : ∀ j B, φ j B = ((Uᴴ * T B * U) j j).re := fun _ _ => rfl
  have φpos : ∀ j (A : Matrix d d ℂ), A.PosSemidef → 0 ≤ φ j A := by
    intro j A hA
    have := ((hT.pos _ hA).conjTranspose_mul_mul_same U).diag_nonneg (i := j)
    exact (Complex.le_def.mp this).1
  have φone : ∀ j, φ j 1 = 1 := by intro j; simp [φdef, hT.unital, hUU]
  have hk : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have trT : ∀ B, ntr (T B) = ntr B := by
    intro B
    have := congrArg Complex.re (hT.trace_pres B)
    simpa [ntr, Complex.div_natCast_re] using this
  have φsum : ∀ B, ∑ j, φ j B = Fintype.card k * ntr B := by
    intro B
    have e : trace (Uᴴ * T B * U) = trace (T B) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [← trT B, ntr, mul_div_cancel₀ _ hk.ne', ← e]
    simp [φdef, trace]
  -- in the eigenbasis `T P` is diagonal
  have hdiag : Uᴴ * T P * U = diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, hU, star_eq_conjTranspose, Function.comp_def] using this
  have φP : ∀ j, φ j P = hH.eigenvalues j := by intro j; simp [φdef, hdiag]
  have hx : ∑ j, φ j P * φ j M = Fintype.card k * ntr (T P * T M) := by
    have e : trace (T P * T M) = trace ((Uᴴ * T P * U) * (Uᴴ * T M * U)) := by
      have : (Uᴴ * T P * U) * (Uᴴ * T M * U) = Uᴴ * (T P * T M) * U := by
        calc _ = Uᴴ * T P * (U * Uᴴ) * T M * U := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU']; simp only [Matrix.mul_assoc, Matrix.one_mul]
      rw [this, trace_mul_comm (Uᴴ * (T P * T M)) U, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [ntr, mul_div_cancel₀ _ hk.ne', e, hdiag]
    simp [trace, diagonal_mul, φP, φdef]
  have hz : ∑ j, φ j (P * M + M * P) / 2 = Fintype.card k * ntr (P * M) := by
    rw [← Finset.sum_div, φsum]
    have : ntr (P * M + M * P) = 2 * ntr (P * M) := by
      simp only [ntr, trace_add, trace_mul_comm M P, Complex.add_re]; ring
    rw [this]; ring
  have hy : ∑ j, (1 - φ j P) * (1 - φ j M)
      = Fintype.card k * (1 - ntr P - ntr M + ntr (T P * T M)) := by
    have : ∀ j, (1 - φ j P) * (1 - φ j M) = 1 - φ j P - φ j M + φ j P * φ j M := by
      intro j; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, φsum, hx]
    simp; ring
  have le1 : ∀ j {A : Matrix d d ℂ}, IsEffect A → 0 ≤ 1 - φ j A := by
    intro j A hA
    have := φpos j _ hA.2
    rwa [map_sub, φone] at this
  have hf : ∀ j ∈ (univ : Finset k), 0 ≤ φ j P * φ j M :=
    fun j _ => mul_nonneg (φpos j _ hP.1) (φpos j _ hM.1)
  have hg : ∀ j ∈ (univ : Finset k), 0 ≤ (1 - φ j P) * (1 - φ j M) :=
    fun j _ => mul_nonneg (le1 j hP) (le1 j hM)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ hf hg
    (fun j _ => state_cs (φ j) (φpos j) (φone j) hP hM)
  have hx0 := Finset.sum_nonneg hf
  have hy0 := Finset.sum_nonneg hg
  rw [Finset.sum_sub_distrib, hz, hx, hy] at cs
  rw [hx] at hx0
  rw [hy] at hy0
  refine ⟨nonneg_of_mul_nonneg_right hx0 hk, nonneg_of_mul_nonneg_right hy0 hk, ?_⟩
  have hk2 : (0 : ℝ) < (Fintype.card k : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hk2
  nlinarith [cs]

section Main

variable [Nonempty d] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {k : ι → Type*} [∀ i, Fintype (k i)] [∀ i, DecidableEq (k i)] [∀ i, Nonempty (k i)]

/-- The score `X = ∑ i, τ (T i P * T i (M i))`. -/
noncomputable def score (T : ∀ i, Matrix d d ℂ →ₗ[ℂ] Matrix (k i) (k i) ℂ)
    (P : Matrix d d ℂ) (M : ι → Matrix d d ℂ) : ℝ := ∑ i, ntr (T i P * T i (M i))

lemma ntr_one {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    ntr (1 : Matrix m m ℂ) = 1 := by
  simp [ntr]

lemma ntr_sum (M : ι → Matrix d d ℂ) : ∑ i, ntr (M i) = ntr (∑ i, M i) := by
  simp [ntr, trace_sum, Finset.sum_div]

lemma effect_of_povm {M : ι → Matrix d d ℂ} (hM : ∀ i, (M i).PosSemidef)
    (hsum : ∑ i, M i = 1) (i : ι) : IsEffect (M i) := by
  refine ⟨hM i, ?_⟩
  rw [← hsum, ← Finset.add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]
  exact posSemidef_sum _ (fun j _ => hM j)

/-- Lower bound before division. -/
lemma lower_aux {T : ∀ i, Matrix d d ℂ →ₗ[ℂ] Matrix (k i) (k i) ℂ} (hT : ∀ i, IsPUT (T i))
    {P : Matrix d d ℂ} (hP : IsEffect P) {M : ι → Matrix d d ℂ}
    (hM : ∀ i, (M i).PosSemidef) (hsum : ∑ i, M i = 1) :
    ntr P ^ 2 ≤ score T P M * (1 + ((Fintype.card ι : ℝ) - 2) * (1 - ntr P)) := by
  have h := fun i => one_map (hT i) hP (effect_of_povm hM hsum i)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => (h i).1) (fun i _ => (h i).2.1) (fun i _ => (h i).2.2)
  have hz : ∑ i, ntr (P * M i) = ntr P := by
    rw [ntr_sum (fun i => P * M i), ← Finset.mul_sum, hsum, Matrix.mul_one]
  have hm : ∑ i, ntr (M i) = 1 := by rw [ntr_sum, hsum, ntr_one]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hz, hm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at cs
  unfold score
  nlinarith [cs]

/-- **Theorem 1 of Q6 (both bounds).** -/
theorem measurement_bounds {T : ∀ i, Matrix d d ℂ →ₗ[ℂ] Matrix (k i) (k i) ℂ}
    (hT : ∀ i, IsPUT (T i)) {P : Matrix d d ℂ} (hP : IsEffect P) {M : ι → Matrix d d ℂ}
    (hM : ∀ i, (M i).PosSemidef) (hsum : ∑ i, M i = 1) (hn : 2 ≤ Fintype.card ι) :
    ntr P ^ 2 / (1 + ((Fintype.card ι : ℝ) - 2) * (1 - ntr P)) ≤ score T P M ∧
    score T P M ≤
      ntr P * ((Fintype.card ι : ℝ) - ntr P) / (1 + ((Fintype.card ι : ℝ) - 2) * ntr P) := by
  have hn' : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have nn : ∀ {A : Matrix d d ℂ}, A.PosSemidef → 0 ≤ ntr A := by
    intro A hA
    exact div_nonneg (Complex.le_def.mp hA.trace_nonneg).1 (Nat.cast_nonneg _)
  have hc : ntr (1 - P) = 1 - ntr P := by
    have := ntr_one (m := d)
    simp only [ntr, trace_sub, Complex.sub_re, sub_div] at this ⊢
    rw [this]
  have ha0 := nn hP.1
  have ha1 : 0 ≤ 1 - ntr P := hc ▸ nn hP.2
  have hP' : IsEffect (1 - P) := ⟨hP.2, by simpa using hP.1⟩
  have hs : score T (1 - P) M = 1 - score T P M := by
    have e : ∀ i, ntr (T i (1 - P) * T i (M i)) = ntr (M i) - ntr (T i P * T i (M i)) := by
      intro i
      have t : ntr (T i (M i)) = ntr (M i) := by
        have := congrArg Complex.re ((hT i).trace_pres (M i))
        simpa [ntr, Complex.div_natCast_re] using this
      rw [map_sub, (hT i).unital, Matrix.sub_mul, Matrix.one_mul, ← t]
      simp only [ntr, trace_sub, Complex.sub_re, sub_div]
    simp only [score, e, Finset.sum_sub_distrib]
    rw [ntr_sum, hsum, ntr_one]
  have L := lower_aux hT hP hM hsum
  have R := lower_aux hT hP' hM hsum
  rw [hs, hc] at R
  have d1 : 0 < 1 + ((Fintype.card ι : ℝ) - 2) * (1 - ntr P) := by positivity
  have d2 : 0 < 1 + ((Fintype.card ι : ℝ) - 2) * ntr P := by positivity
  exact ⟨(div_le_iff₀ d1).mpr L, (le_div_iff₀ d2).mpr (by nlinarith [R])⟩

end Main

end Q6

#print axioms Q6.measurement_bounds
