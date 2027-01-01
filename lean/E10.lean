/-
E10 · Cota inferior de densidad para memoria preparada reversible (sección 6)
Lean 4.37.1 con Mathlib 4.37.1. Desde lean/: lake exe cache get && lake build E10

Enunciado principal: `density_lower_bound`, y como límite inferior `density_liminf`.
Una máquina fija de n estados arranca en un estado q. Cada lectura actúa sobre la memoria por
una permutación, también la de t = 0. La preparación ν es cualquier probabilidad sobre la cadena
infinita de E8. Si con probabilidad uno la estimación es correcta bajo ambas leyes para todo
t ≥ T, con T fijo, entonces el límite inferior de la divergencia por celda en [-L, L] es al menos
  δ n = 1 − ½ log₂ (h ⌊(n+1)/2⌋ · h ⌈(n+1)/2⌉),   h k = 2 cos (π/(2k+1)).

Se demuestra todo el camino: las lecturas a partir de las leyes, el recuento de ventanas, la cota
de entropía por el soporte, el lema espectral por sumas parciales y el reparto óptimo de estados.
Hay dos cambios respecto del texto de la nota. En lugar de un vector de Perron se usa un vector
con μ x ≤ M x, obtenido por compacidad. El reparto óptimo sale del producto de cosenos, sin
derivadas.

No se formaliza la construcción que alcanza δ n, ni su comportamiento asintótico, ni el plazo
aleatorio, ni los casos con arranque arbitrario o actualización libre. Por tanto este archivo
prueba que no se puede bajar de δ n, sin probar que δ n se alcance.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Sequences
import Mathlib.Tactic

open Finset Filter Topology MeasureTheory

namespace E10

/-! ### Camino con un bucle y reparto de estados -/

/-- Radio espectral del camino de `k` vértices con un bucle en el último. -/
noncomputable def h (k : ℕ) : ℝ := 2 * Real.cos (Real.pi / (2 * k + 1))

lemma angle_pos (k : ℕ) : 0 < Real.pi / (2 * (k : ℝ) + 1) := by positivity

lemma angle_le {k : ℕ} (hk : 1 ≤ k) : Real.pi / (2 * (k : ℝ) + 1) ≤ Real.pi / 3 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

lemma one_le_h {k : ℕ} (hk : 1 ≤ k) : 1 ≤ h k := by
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (angle_pos k).le
    (by linarith [Real.pi_pos]) (angle_le hk)
  rw [Real.cos_pi_div_three] at h1
  unfold h; linarith

lemma path_sum (θ : ℝ) (S : ℕ → ℝ) (h0 : S 0 = 0) (m : ℕ) :
    ∑ j ∈ range m, Real.sin ((j + 1 : ℕ) * θ) * (S j + S (j + 2)) =
      2 * Real.cos θ * ∑ j ∈ range m, Real.sin ((j + 1 : ℕ) * θ) * S (j + 1)
        + Real.sin (m * θ) * S (m + 1) - Real.sin ((m + 1 : ℕ) * θ) * S m := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have e : Real.sin ((m + 1 + 1 : ℕ) * θ) =
        2 * Real.cos θ * Real.sin ((m + 1 : ℕ) * θ) - Real.sin (m * θ) := by
      have a : ((m + 1 + 1 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have b : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [a, b, Real.sin_add, Real.sin_sub]; ring
    rw [e]; ring

/-- Comparación con el camino de `k` vértices y un bucle en el último. -/
lemma path_bound {k : ℕ} (hk : 1 ≤ k) {S : ℕ → ℝ} {μ : ℝ} (h0 : S 0 = 0)
    (hS : ∀ j, 0 ≤ S j) (h1 : 0 < S 1)
    (hj : ∀ j, j + 1 < k → μ * S (j + 1) ≤ S j + S (j + 2))
    (hl : μ * S k ≤ S (k - 1) + S k) : μ ≤ h k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hl
  set θ := Real.pi / (2 * ((m + 1 : ℕ) : ℝ) + 1) with hθ
  have hθ0 : 0 < θ := angle_pos _
  have hden : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
  have hπ : (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ = Real.pi := by rw [hθ]; field_simp
  have hv : ∀ j : ℕ, j ≤ m → 0 < Real.sin ((j + 1 : ℕ) * θ) := by
    intro j hjm
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← hπ]
    apply mul_lt_mul_of_pos_right _ hθ0
    have : ((j + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hjm
    have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hrefl : Real.sin ((m + 1 + 1 : ℕ) * θ) = Real.sin ((m + 1 : ℕ) * θ) := by
    rw [← Real.sin_pi_sub, ← hπ]; congr 1; push_cast; ring
  have hlast : 2 * Real.cos θ * Real.sin ((m + 1 : ℕ) * θ) =
      Real.sin (m * θ) + Real.sin ((m + 1 : ℕ) * θ) := by
    have a : ((m + 1 + 1 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have b : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have c := hrefl
    rw [a, Real.sin_add] at c
    rw [b, Real.sin_sub]; linarith
  set P := ∑ j ∈ range (m + 1), Real.sin ((j + 1 : ℕ) * θ) * S (j + 1) with hP
  have hPpos : 0 < P := by
    apply sum_pos' (fun j hj => mul_nonneg (hv j (by simpa [Nat.lt_succ_iff] using hj)).le (hS _))
    exact ⟨0, by simp, mul_pos (hv 0 (by omega)) h1⟩
  have key : μ * P ≤ 2 * Real.cos θ * P := by
    have a : ∑ j ∈ range m, Real.sin ((j + 1 : ℕ) * θ) * (μ * S (j + 1)) ≤
        ∑ j ∈ range m, Real.sin ((j + 1 : ℕ) * θ) * (S j + S (j + 2)) := by
      apply sum_le_sum; intro j hjm
      have hjm := mem_range.1 hjm
      exact mul_le_mul_of_nonneg_left (hj j (by omega)) (hv j (by omega)).le
    rw [path_sum θ S h0 m] at a
    have b := mul_le_mul_of_nonneg_left hl (hv m le_rfl).le
    have c : μ * P = ∑ j ∈ range m, Real.sin ((j + 1 : ℕ) * θ) * (μ * S (j + 1))
        + Real.sin ((m + 1 : ℕ) * θ) * (μ * S (m + 1)) := by
      rw [hP, mul_sum, sum_range_succ]; congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · ring
    have d : 2 * Real.cos θ * P = 2 * Real.cos θ * (∑ j ∈ range m, Real.sin ((j + 1 : ℕ) * θ) * S (j + 1))
        + (2 * Real.cos θ * Real.sin ((m + 1 : ℕ) * θ)) * S (m + 1) := by
      rw [hP, sum_range_succ]; ring
    rw [c, d, hlast]
    linarith
  exact le_of_mul_le_mul_right key hPpos

lemma h_mono {j k : ℕ} (hjk : j ≤ k) : h j ≤ h k := by
  have a : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hj : (0 : ℝ) ≤ j := by positivity
  have b : Real.pi / (2 * (k : ℝ) + 1) ≤ Real.pi / (2 * (j : ℝ) + 1) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith)
  have c : Real.pi / (2 * (j : ℝ) + 1) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  have := Real.cos_le_cos_of_nonneg_of_le_pi (angle_pos k).le c b
  unfold h; linarith

/-- Con suma fija, acercar los dos tamaños aumenta el producto. -/
lemma h_mul_le {j k a d : ℕ} (hj : 1 ≤ j) (hja : j ≤ a) (had : a ≤ d) (hs : j + k = a + d) :
    h j * h k ≤ h a * h d := by
  have hdk : d ≤ k := by omega
  have R : (j : ℝ) + k = a + d := by exact_mod_cast hs
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ja : (j : ℝ) ≤ a := by exact_mod_cast hja
  have ad : (a : ℝ) ≤ d := by exact_mod_cast had
  have dk : (d : ℝ) ≤ k := by exact_mod_cast hdk
  have π0 := Real.pi_pos
  set A := Real.pi / (2 * (j : ℝ) + 1) with hA
  set B := Real.pi / (2 * (k : ℝ) + 1) with hB
  set C := Real.pi / (2 * (a : ℝ) + 1) with hC
  set D := Real.pi / (2 * (d : ℝ) + 1) with hD
  have AC : C ≤ A := div_le_div_of_nonneg_left π0.le (by linarith) (by linarith)
  have DC : D ≤ C := div_le_div_of_nonneg_left π0.le (by linarith) (by linarith)
  have BD : B ≤ D := div_le_div_of_nonneg_left π0.le (by linarith) (by linarith)
  have A3 : A ≤ Real.pi / 3 := angle_le hj
  have B0 : 0 < B := angle_pos k
  have sumle : C + D ≤ A + B := by
    have e1 : C + D = Real.pi * (2 * (a + d : ℝ) + 2) / ((2 * a + 1) * (2 * d + 1)) := by
      rw [hC, hD]; field_simp; ring
    have e2 : A + B = Real.pi * (2 * (a + d : ℝ) + 2) / ((2 * j + 1) * (2 * k + 1)) := by
      rw [hA, hB, ← R]; field_simp; ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_left
    · have : (0 : ℝ) ≤ 2 * (a + d : ℝ) + 2 := by linarith
      positivity
    · have : (0 : ℝ) < 2 * k + 1 := by linarith
      have : (0 : ℝ) < 2 * j + 1 := by linarith
      positivity
    · have : (k : ℝ) = a + d - j := by linarith
      rw [this]
      nlinarith [mul_nonneg (sub_nonneg.2 ja) (show (0 : ℝ) ≤ d - j by linarith)]
  have c1 := Real.cos_le_cos_of_nonneg_of_le_pi (x := C + D) (y := A + B)
    (by linarith) (by linarith) sumle
  have c2 := Real.cos_le_cos_of_nonneg_of_le_pi (x := C - D) (y := A - B)
    (by linarith) (by linarith) (by linarith)
  rw [Real.cos_add, Real.cos_add] at c1
  rw [Real.cos_sub, Real.cos_sub] at c2
  show 2 * Real.cos A * (2 * Real.cos B) ≤ 2 * Real.cos C * (2 * Real.cos D)
  linarith

lemma h_prod_le {n j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hs : j + k ≤ n + 1) :
    h j * h k ≤ h ((n + 1) / 2) * h ((n + 2) / 2) := by
  wlog hjk : j ≤ k generalizing j k
  · rw [mul_comm]; exact this hk hj (by omega) (by omega)
  calc h j * h k ≤ h j * h (n + 1 - j) :=
        mul_le_mul_of_nonneg_left (h_mono (by omega)) (by linarith [one_le_h hj])
    _ ≤ _ := h_mul_le hj (by omega) (by omega) (by omega)

/-! ### Lema espectral -/

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (f : V → Bool → V) (g : V → Bool → Bool)

/-- Transiciones cuya estimación es `i`. -/
def op (i : Bool) (x : V → ℝ) (v : V) : ℝ := ∑ r, if g v r = i then x (f v r) else 0

/-- Ningún conjunto propio no vacío es cerrado. -/
def Trans : Prop := ∀ J : Finset V, J.Nonempty → (∀ v ∈ J, ∀ r, f v r ∈ J) → J = univ

/-- Estados cuyas dos salidas son del color `i`. -/
def pureRows (i : Bool) : Finset V := univ.filter fun v => ∀ r, g v r = i

/-- Presupuesto del color `i`. -/
def K (i : Bool) : ℕ := (pureRows g i).card + if ∃ v, g v false ≠ g v true then 1 else 0

variable {f g}

lemma arc_sum (hf : ∀ r, Function.Bijective fun v => f v r) (x : V → ℝ) (J : Finset V) (θ : ℝ)
    (hin : ∀ v ∈ J, θ ≤ x v) (hout : ∀ v ∉ J, x v ≤ θ) (A : Finset (V × Bool)) :
    ∑ a ∈ A, x (f a.1 a.2) ≤ θ * A.card + 2 * ∑ v ∈ J, (x v - θ) := by
  set p : V → ℝ := fun v => if v ∈ J then x v - θ else 0 with hp
  have p0 : ∀ v, 0 ≤ p v := by
    intro v; by_cases hv : v ∈ J
    · simp [hp, hv, hin v hv]
    · simp [hp, hv]
  have px : ∀ v, x v ≤ θ + p v := by
    intro v; by_cases hv : v ∈ J
    · simp [hp, hv]
    · simp [hp, hv, hout v hv]
  calc ∑ a ∈ A, x (f a.1 a.2) ≤ ∑ a ∈ A, (θ + p (f a.1 a.2)) := sum_le_sum fun a _ => px _
    _ = θ * A.card + ∑ a ∈ A, p (f a.1 a.2) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ θ * A.card + ∑ a : V × Bool, p (f a.1 a.2) := by
        exact add_le_add le_rfl
          (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun a _ _ => p0 (f a.1 a.2))
    _ = θ * A.card + 2 * ∑ v ∈ J, (x v - θ) := by
        congr 1
        rw [Fintype.sum_prod_type_right]
        have : ∀ r, ∑ v, p (f v r) = ∑ v, p v := fun r => (hf r).sum_comp p
        simp only [this, Fintype.sum_bool]
        rw [hp, sum_ite_mem, univ_inter]; ring

/-- Lema espectral: un subvector propio no negativo del color `i` tiene valor a lo sumo `h (K i)`. -/
theorem spectral (hf : ∀ r, Function.Bijective fun v => f v r) (ht : Trans f) (i : Bool)
    (hi : ∃ v r, g v r = i) (hi' : ∃ v r, g v r ≠ i)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hx0 : ∃ v, 0 < x v) {μ : ℝ}
    (hμ : ∀ v, μ * x v ≤ op f g i x v) : μ ≤ h (K g i) := by
  classical
  have hK1 : 1 ≤ K g i := by
    unfold K
    split_ifs with hm
    · omega
    · push Not at hm
      obtain ⟨v, r, hv⟩ := hi
      have : v ∈ pureRows g i := by
        simp only [pureRows, mem_filter, mem_univ, true_and]
        intro r'; have := hm v; cases r <;> cases r' <;> simp_all
      have := card_pos.2 ⟨v, this⟩; omega
  rcases le_or_gt μ 0 with hμ0 | hμ0
  · linarith [one_le_h hK1]
  set N := Fintype.card V with hN
  -- orden decreciente
  obtain ⟨e, he⟩ : ∃ e : Fin N ≃ V, Antitone (x ∘ e) := by
    let e0 := (Fintype.equivFin V).symm
    let σ := Tuple.sort fun j => -x (e0 j)
    refine ⟨σ.trans e0, fun a b hab => ?_⟩
    have := Tuple.monotone_sort (fun j => -x (e0 j)) hab
    simpa using this
  let J : ℕ → Finset V := fun j => univ.filter fun v => (e.symm v : ℕ) < j
  let S : ℕ → ℝ := fun j => ∑ v ∈ J j, x v
  have memJ : ∀ j v, v ∈ J j ↔ (e.symm v : ℕ) < j := fun j v => by simp [J]
  have Jsucc : ∀ j (hj : j < N), J (j + 1) = insert (e ⟨j, hj⟩) (J j) := by
    intro j hj; ext v
    rw [mem_insert, memJ, memJ, ← e.symm_apply_eq, Fin.ext_iff]; simp only; omega
  have notJ : ∀ j (hj : j < N), e ⟨j, hj⟩ ∉ J j := fun j hj => by simp [memJ]
  have Jcard : ∀ j, j ≤ N → (J j).card = j := by
    intro j; induction j with
    | zero => intro _; simp [J]
    | succ j ih => intro hj; rw [Jsucc j hj, card_insert_of_notMem (notJ j hj), ih (by omega)]
  have Ssucc : ∀ j (hj : j < N), S (j + 1) = S j + x (e ⟨j, hj⟩) := by
    intro j hj; simp only [S]; rw [Jsucc j hj, sum_insert (notJ j hj), add_comm]
  have hin : ∀ j (hj : j < N), ∀ v ∈ J (j + 1), x (e ⟨j, hj⟩) ≤ x v := by
    intro j hj v hv
    have := he (show e.symm v ≤ ⟨j, hj⟩ from Nat.lt_succ_iff.1 ((memJ _ _).1 hv))
    simpa using this
  have hout : ∀ j (hj : j < N), ∀ v ∉ J j, x v ≤ x (e ⟨j, hj⟩) := by
    intro j hj v hv
    have := he (show (⟨j, hj⟩ : Fin N) ≤ e.symm v from by
      have := (memJ j v).not.1 hv; exact Fin.le_def.2 (by simpa using this))
    simpa using this
  have hout' : ∀ j (hj : j < N), ∀ v ∉ J (j + 1), x v ≤ x (e ⟨j, hj⟩) := by
    intro j hj v hv
    exact hout j hj v fun hc => hv ((memJ _ _).2 (by have := (memJ _ _).1 hc; omega))
  -- arcos que salen de J
  let A : Finset V → Finset (V × Bool) := fun J => (J ×ˢ univ).filter fun a => g a.1 a.2 = i
  have Asum : ∀ J, μ * ∑ v ∈ J, x v ≤ ∑ a ∈ A J, x (f a.1 a.2) := by
    intro J
    rw [mul_sum, sum_filter, sum_product]
    exact sum_le_sum fun v _ => hμ v
  have Acard : ∀ J (a : V × Bool), a.1 ∈ J → a ∉ A J → ((A J).card : ℝ) ≤ 2 * J.card - 1 := by
    intro J a ha haA
    have : A J ⊆ (J ×ˢ univ).erase a := fun b hb =>
      mem_erase.2 ⟨fun hc => haA (hc ▸ hb), (mem_filter.1 hb).1⟩
    have h1 := card_le_card this
    have hm : a ∈ J ×ˢ (univ : Finset Bool) := by simp [ha]
    have h2 := card_erase_add_one hm
    rw [card_product] at h2
    simp only [card_univ, Fintype.card_bool] at h2
    have : (A J).card + 1 ≤ 2 * J.card := by omega
    have : ((A J).card : ℝ) + 1 ≤ 2 * J.card := by exact_mod_cast this
    linarith
  have Acard2 : ∀ J, ((A J).card : ℝ) ≤ 2 * J.card := by
    intro J
    have h1 := card_filter_le (J ×ˢ (univ : Finset Bool)) fun a => g a.1 a.2 = i
    rw [card_product] at h1
    simp only [card_univ, Fintype.card_bool] at h1
    have : (A J).card ≤ 2 * J.card := by simpa [A, mul_comm] using h1
    exact_mod_cast this
  have Jsub : ∀ j (hj : j < N), ∑ v ∈ J (j + 1), (x v - x (e ⟨j, hj⟩)) =
      S (j + 1) - (j + 1) * x (e ⟨j, hj⟩) := by
    intro j hj
    rw [sum_sub_distrib, sum_const, Jcard _ hj, nsmul_eq_mul]; push_cast; rfl
  -- cota con un arco menos
  have stepA : ∀ j (hj : j < N) (a : V × Bool), a.1 ∈ J (j + 1) → a ∉ A (J (j + 1)) →
      μ * S (j + 1) ≤ S j + S (j + 1) := by
    intro j hj a ha haA
    have h1 := (Asum (J (j + 1))).trans
      (arc_sum hf x (J (j + 1)) (x (e ⟨j, hj⟩)) (hin j hj) (hout' j hj) _)
    have h2 := mul_le_mul_of_nonneg_left (Acard _ a ha haA) (hx (e ⟨j, hj⟩))
    rw [Jcard _ hj] at h2
    rw [Jsub] at h1
    have h3 := Ssucc j hj
    push_cast at h2
    change μ * S (j + 1) ≤ _ at h1
    linarith
  -- paso general con una salida
  have step : ∀ j (hj : j + 1 < N), μ * S (j + 1) ≤ S j + S (j + 1) + x (e ⟨j + 1, hj⟩) := by
    intro j hj
    have hj' : j < N := by omega
    obtain ⟨v, hv, r, hr⟩ : ∃ v ∈ J (j + 1), ∃ r, f v r ∉ J (j + 1) := by
      by_contra hc; push Not at hc
      have h1 := ht (J (j + 1)) (card_pos.1 (by rw [Jcard _ (by omega)]; omega)) hc
      have h2 := Jcard (j + 1) (by omega)
      rw [h1, card_univ] at h2; omega
    by_cases ha : (v, r) ∈ A (J (j + 1))
    · have h1 := Asum (J (j + 1))
      rw [← add_sum_erase _ _ ha] at h1
      have h2 := arc_sum hf x (J (j + 1)) (x (e ⟨j, hj'⟩)) (hin j hj') (hout' j hj')
        ((A (J (j + 1))).erase (v, r))
      have h3 : (((A (J (j + 1))).erase (v, r)).card : ℝ) ≤ 2 * (j + 1) - 1 := by
        have h4 := Acard2 (J (j + 1))
        rw [Jcard _ hj'] at h4
        have h5 : (((A (J (j + 1))).erase (v, r)).card : ℝ) + 1 = (A (J (j + 1))).card := by
          exact_mod_cast card_erase_add_one ha
        push_cast at h4; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (hx (e ⟨j, hj'⟩))
      have h5 := hout (j + 1) hj _ hr
      have h6 := Ssucc j hj'
      rw [Jsub] at h2
      change μ * S (j + 1) ≤ _ at h1
      simp only at h1
      linarith
    · linarith [stepA j hj' (v, r) hv ha, hx (e ⟨j + 1, hj⟩)]
  have hpN : (pureRows g i).card < N := by
    obtain ⟨v, r, hv⟩ := hi'
    exact card_lt_univ_of_notMem (x := v) (by simp only [pureRows, mem_filter, mem_univ, true_and]; exact fun hc => hv (hc r))
  have hKN : K g i ≤ N := by unfold K; split_ifs <;> omega
  have Sn : ∀ j, 0 ≤ S j := fun j => sum_nonneg fun v _ => hx v
  have N0 : 0 < N := by omega
  refine path_bound hK1 (S := S) (by simp [S, J]) Sn ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := hx0
    have h1 := hout 0 N0 v (by simp [memJ])
    have := Ssucc 0 N0
    have := Sn 0
    simp only [zero_add] at *
    linarith
  · intro j hj
    have := step j (by omega)
    rw [Ssucc (j + 1) (by omega)]; linarith
  · obtain ⟨m, hm⟩ : ∃ m, K g i = m + 1 := ⟨K g i - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    by_cases hmix : ∃ v, g v false ≠ g v true
    · -- hay filas mixtas
      have hpm : (pureRows g i).card = m := by simp only [K, ite_eq_left hmix] at hm; omega
      obtain ⟨v, hv, hvp⟩ : ∃ v ∈ J (m + 1), v ∉ pureRows g i := by
        by_contra hc; push Not at hc
        have := card_le_card (show J (m + 1) ⊆ pureRows g i from hc)
        rw [Jcard _ (by omega)] at this; omega
      obtain ⟨r, hr⟩ : ∃ r, g v r ≠ i := by
        by_contra hc; push Not at hc; exact hvp (by simp [pureRows]; simpa using hc)
      exact stepA m (by omega) (v, r) hv (by simp [A, hr])
    · -- todas las filas son puras
      have hpm : (pureRows g i).card = m + 1 := by simp only [K, ite_eq_right hmix] at hm; omega
      have hmN : m + 1 < N := by omega
      obtain ⟨v, hv, hvp⟩ : ∃ v ∈ J (m + 1 + 1), v ∉ pureRows g i := by
        by_contra hc; push Not at hc
        have := card_le_card (show J (m + 1 + 1) ⊆ pureRows g i from hc)
        rw [Jcard _ (by omega)] at this; omega
      push Not at hmix
      have hno : ∀ r, g v r ≠ i := by
        intro r hr; apply hvp
        simp only [pureRows, mem_filter, mem_univ, true_and]
        intro r'; have := hmix v; cases r <;> cases r' <;> simp_all
      have h1 := hμ v
      have h2 : op f g i x v = 0 := by simp [op, hno]
      rw [h2] at h1
      have h3 : x v ≤ 0 := by
        by_contra hc; push Not at hc; linarith [mul_pos hμ0 hc]
      have h4 := hin (m + 1) hmN v hv
      have := step m hmN
      linarith

lemma K_add_le (g : V → Bool → Bool) : K g false + K g true ≤ Fintype.card V + 1 := by
  have hd : Disjoint (pureRows g false) (pureRows g true) := by
    rw [disjoint_left]; intro v h1 h2
    simp only [pureRows, mem_filter, mem_univ, true_and] at h1 h2
    have := h1 false; have := h2 false; simp_all
  have h1 := card_union_of_disjoint hd
  unfold K
  split_ifs with hm
  · obtain ⟨v, hv⟩ := hm
    have : v ∉ pureRows g false ∪ pureRows g true := by
      simp only [pureRows, mem_union, mem_filter, mem_univ, true_and, not_or]
      constructor <;> intro hc <;> exact hv (by rw [hc, hc])
    have := card_lt_univ_of_notMem this
    omega
  · have := card_le_univ (pureRows g false ∪ pureRows g true)
    omega

omit [DecidableEq V] in
lemma one_le_K {i : Bool} (hi : ∃ v r, g v r = i) : 1 ≤ K g i := by
  unfold K
  split_ifs with hm
  · omega
  · push Not at hm
    obtain ⟨v, r, hv⟩ := hi
    have : v ∈ pureRows g i := by
      simp only [pureRows, mem_filter, mem_univ, true_and]
      intro r'; have := hm v; cases r <;> cases r' <;> simp_all
    have := card_pos.2 ⟨v, this⟩; omega

/-! ### Crecimiento de las palabras correctas -/

/-- Palabras de longitud `m` que, leídas desde `v`, producen siempre la estimación `i`. -/
def words (f : V → Bool → V) (g : V → Bool → Bool) (i : Bool) : ℕ → V → Finset (List Bool)
  | 0, _ => {[]}
  | m + 1, v => univ.biUnion fun r =>
      if g v r = i then (words f g i m (f v r)).image (List.cons r) else ∅

omit [Fintype V] [DecidableEq V] in
lemma card_words_succ (i : Bool) (m : ℕ) (v : V) :
    ((words f g i (m + 1) v).card : ℝ) ≤ op f g i (fun w => ((words f g i m w).card : ℝ)) v := by
  have h1 : (words f g i (m + 1) v).card ≤
      ∑ r, if g v r = i then (words f g i m (f v r)).card else 0 := by
    refine card_biUnion_le.trans (sum_le_sum fun r _ => ?_)
    split_ifs
    · exact card_image_le
    · simp
  have h2 : ((words f g i (m + 1) v).card : ℝ) ≤
      ((∑ r, if g v r = i then (words f g i m (f v r)).card else 0 : ℕ) : ℝ) := by
    exact_mod_cast h1
  refine h2.trans (le_of_eq ?_)
  simp [op]

omit [Fintype V] [DecidableEq V] in
lemma op_mono (i : Bool) {x y : V → ℝ} (hxy : ∀ v, x v ≤ y v) (v : V) :
    op f g i x v ≤ op f g i y v := by
  refine sum_le_sum fun r _ => ?_
  split_ifs
  · exact hxy _
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
lemma op_smul (i : Bool) (c : ℝ) (x : V → ℝ) (v : V) :
    op f g i (fun w => c * x w) v = c * op f g i x v := by
  simp only [op, mul_sum]
  exact sum_congr rfl fun r _ => by split_ifs <;> simp

/-- Envolvente creciente de los recuentos divididos por `μ ^ m`. -/
noncomputable def envelope (f : V → Bool → V) (g : V → Bool → Bool) (i : Bool) (μ : ℝ) :
    ℕ → V → ℝ
  | 0, _ => 1
  | m + 1, v => max 1 (op f g i (envelope f g i μ m) v / μ)

/-- Para toda tasa mayor que `h (K i)`, las palabras correctas crecen como mucho a esa tasa. -/
theorem growth (hf : ∀ r, Function.Bijective fun v => f v r) (ht : Trans f) (i : Bool)
    (hi : ∃ v r, g v r = i) (hi' : ∃ v r, g v r ≠ i) {μ : ℝ} (hμ : h (K g i) < μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m v, ((words f g i m v).card : ℝ) ≤ C * μ ^ m := by
  classical
  have μ1 : 1 < μ := (one_le_h (one_le_K hi)).trans_lt hμ
  have μ0 : 0 < μ := by linarith
  let X : ℕ → V → ℝ := envelope f g i μ
  have Xs : ∀ m v, X (m + 1) v = max 1 (op f g i (X m) v / μ) := fun _ _ => rfl
  have X1 : ∀ m v, 1 ≤ X m v := by
    intro m v; cases m with
    | zero => exact le_rfl
    | succ m => rw [Xs]; exact le_max_left _ _
  have Xmono : ∀ m v, X m v ≤ X (m + 1) v := by
    intro m; induction m with
    | zero => intro v; exact X1 1 v
    | succ m ih =>
      intro v; rw [Xs, Xs (m + 1)]
      exact max_le_max le_rfl (div_le_div_of_nonneg_right (op_mono i ih v) μ0.le)
  have Xw : ∀ m v, ((words f g i m v).card : ℝ) ≤ μ ^ m * X m v := by
    intro m; induction m with
    | zero => intro v; simp [words, X, envelope]
    | succ m ih =>
      intro v
      refine (card_words_succ i m v).trans ((op_mono i ih v).trans ?_)
      rw [op_smul, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := le_max_right 1 (op f g i (X m) v / μ)
      rw [← Xs, div_le_iff₀ μ0] at this; linarith
  have Xop : ∀ m v, μ * X m v ≤ op f g i (X m) v + μ := by
    intro m v
    have h1 := Xmono m v
    have h2 : X (m + 1) v ≤ op f g i (X m) v / μ + 1 := by
      rw [Xs]; apply max_le
      · have : 0 ≤ op f g i (X m) v := sum_nonneg fun r _ => by
          split_ifs
          · linarith [X1 m (f v r)]
          · exact le_rfl
        have := div_nonneg this μ0.le; linarith
      · linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) μ0.le
    rwa [mul_add, mul_div_cancel₀ _ μ0.ne', mul_one] at h3
  rcases Classical.em (∃ C : ℝ, ∀ m v, X m v ≤ C) with hb | hb
  · obtain ⟨C, hC⟩ := hb
    refine ⟨max 1 C, le_max_left _ _, fun m v => (Xw m v).trans ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC m v).trans (le_max_right _ _)) (by positivity)
  exfalso
  push Not at hb
  have hb' : ∀ n : ℕ, ∃ m, (n + 1 : ℝ) < ‖X m‖ := by
    intro n; obtain ⟨m, v, hv⟩ := hb (n + 1)
    exact ⟨m, hv.trans_le ((le_abs_self _).trans (norm_le_pi_norm (X m) v))⟩
  choose m hm using hb'
  have npos : ∀ n, 0 < ‖X (m n)‖ := fun n => lt_trans (by positivity) (hm n)
  let z : ℕ → V → ℝ := fun n w => ‖X (m n)‖⁻¹ * X (m n) w
  have hz : ∀ n, z n ∈ Metric.sphere (0 : V → ℝ) 1 := by
    intro n
    have : z n = ‖X (m n)‖⁻¹ • X (m n) := rfl
    rw [mem_sphere_zero_iff_norm, this, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (npos n).ne']
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : V → ℝ) 1).tendsto_subseq hz
  have hl : ∀ w, Tendsto (fun n => z (φ n) w) atTop (𝓝 (a w)) := tendsto_pi_nhds.1 hlim
  have a0 : ∀ w, 0 ≤ a w := fun w => ge_of_tendsto' (hl w) fun n =>
    mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (by linarith [X1 (m (φ n)) w])
  have a1 : ∃ w, 0 < a w := by
    by_contra hc; push Not at hc
    have : a = 0 := funext fun w => le_antisymm (hc w) (a0 w)
    rw [this] at ha; simp at ha
  have hop : ∀ w, Tendsto (fun n => op f g i (z (φ n)) w) atTop (𝓝 (op f g i a w)) := by
    intro w
    refine tendsto_finsetSum _ fun r _ => ?_
    split_ifs
    · exact hl _
    · exact tendsto_const_nhds
  have hsmall : Tendsto (fun n : ℕ => μ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul μ
  have hsub : ∀ w, μ * a w ≤ op f g i a w := by
    intro w
    have h2 := (hop w).add (hsmall.comp hφ.tendsto_atTop)
    rw [add_zero] at h2
    refine le_of_tendsto_of_tendsto' ((hl w).const_mul μ) h2 fun n => ?_
    have h3 := mul_le_mul_of_nonneg_left (Xop (m (φ n)) w) (inv_nonneg.2 (npos (φ n)).le)
    have h4 : ‖X (m (φ n))‖⁻¹ ≤ 1 / ((φ n : ℝ) + 1) := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (hm _).le
    have h5 := mul_le_mul_of_nonneg_left h4 μ0.le
    have h6 : op f g i (z (φ n)) w = ‖X (m (φ n))‖⁻¹ * op f g i (X (m (φ n))) w := op_smul _ _ _ _
    simp only [Function.comp]
    rw [h6]
    have h7 : μ * z (φ n) w = ‖X (m (φ n))‖⁻¹ * (μ * X (m (φ n)) w) := by
      simp only [z]; ring
    rw [h7]; linarith
  exact absurd (spectral hf ht i hi hi' a0 a1 hsub) (not_le.2 hμ)

/-! ### Cadena infinita, sensor y preparación -/

/-- Las dos pistas binarias `(A, B)`. -/
abbrev Conf := (ℤ → Bool) × (ℤ → Bool)

/-- Ley `false`: `A` a la derecha y `B` a la izquierda. Ley `true`: al revés. -/
def shift (law : Bool) (ω : Conf) : Conf :=
  if law then (fun j => ω.1 (j + 1), fun j => ω.2 (j - 1))
  else (fun j => ω.1 (j - 1), fun j => ω.2 (j + 1))

def sensor (ω : Conf) : Bool := xor (ω.1 0) (ω.2 0)

/-- Lectura en el instante `t`. -/
def reading (law : Bool) (ω : Conf) (t : ℕ) : Bool := sensor ((shift law)^[t] ω)

lemma reading_false (ω : Conf) (t : ℕ) : reading false ω t = xor (ω.1 (-t)) (ω.2 t) := by
  have : ∀ t : ℕ, (shift false)^[t] ω = (fun j => ω.1 (j - t), fun j => ω.2 (j + t)) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [shift, Bool.false_eq_true, ite_false]
      refine Prod.ext (funext fun j => congrArg ω.1 ?_) (funext fun j => congrArg ω.2 ?_) <;>
        (push_cast; ring)
  simp [reading, this, sensor]

lemma reading_true (ω : Conf) (t : ℕ) : reading true ω t = xor (ω.1 t) (ω.2 (-t)) := by
  have : ∀ t : ℕ, (shift true)^[t] ω = (fun j => ω.1 (j + t), fun j => ω.2 (j - t)) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [shift, ite_true]
      refine Prod.ext (funext fun j => congrArg ω.1 ?_) (funext fun j => congrArg ω.2 ?_) <;>
        (push_cast; ring)
  simp [reading, this, sensor]

/-- Memoria en el instante `t` con lecturas `r`. La lectura en `t = 0` también actualiza. -/
def state (f : V → Bool → V) (q : V) (r : ℕ → Bool) : ℕ → V
  | 0 => q
  | t + 1 => f (state f q r t) (r t)

/-- Con ambas leyes, la estimación es la ley verdadera desde el plazo `T`. -/
def Correct (f : V → Bool → V) (g : V → Bool → Bool) (q : V) (T : ℕ) (ω : Conf) : Prop :=
  ∀ law, ∀ t, T ≤ t → g (state f q (reading law ω) t) (reading law ω t) = law

omit [Fintype V] [DecidableEq V] in
lemma state_add (q : V) (r : ℕ → Bool) (T t : ℕ) :
    state f q r (T + t) = state f (state f q r T) (fun s => r (T + s)) t := by
  induction t with
  | zero => rfl
  | succ t ih => show f (state f q r (T + t)) _ = _; rw [ih]; rfl

omit [Fintype V] [DecidableEq V] in
lemma mem_words (i : Bool) (m : ℕ) : ∀ (q : V) (r : ℕ → Bool),
    (∀ t, t < m → g (state f q r t) (r t) = i) → (List.range m).map r ∈ words f g i m q := by
  induction m with
  | zero => intro q r _; simp [words]
  | succ m ih =>
    intro q r hr
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [words, mem_biUnion, mem_univ, true_and]
    have h0 : g q (r 0) = i := hr 0 (by omega)
    refine ⟨r 0, ?_⟩
    rw [ite_eq_left h0]
    refine mem_image_of_mem _ (ih (f q (r 0)) (r ∘ Nat.succ) fun t ht => ?_)
    have h1 := hr (1 + t) (by omega)
    rw [state_add q r 1 t] at h1
    have e : (fun s => r (1 + s)) = r ∘ Nat.succ := by
      funext s; simp [Nat.add_comm]
    rw [e] at h1
    simpa [state, Nat.add_comm] using h1

/-- Ventana `[-L, L]` y configuraciones en ella. -/
abbrev Win (L : ℕ) := (Icc (-(L : ℤ)) L → Bool) × (Icc (-(L : ℤ)) L → Bool)

def restr (L : ℕ) (ω : Conf) : Win L := (fun j => ω.1 j, fun j => ω.2 j)

lemma measurable_restr (L : ℕ) : Measurable (restr L) := by
  unfold restr; fun_prop

/-- Marginal de la preparación en la ventana. -/
noncomputable def marg (ν : Measure Conf) (L : ℕ) (w : Win L) : ℝ := ν.real (restr L ⁻¹' {w})

/-- Divergencia en bits entre la marginal y la distribución uniforme de la ventana. -/
noncomputable def D (ν : Measure Conf) (L : ℕ) : ℝ :=
  ∑ w : Win L, marg ν L w * Real.logb 2 (marg ν L w / (Fintype.card (Win L) : ℝ)⁻¹)

lemma card_win (L : ℕ) : Fintype.card (Win L) = 2 ^ (2 * L + 1) * 2 ^ (2 * L + 1) := by
  have : ((L : ℤ) + 1 + (L : ℤ)).toNat = 2 * L + 1 := by omega
  simp [Win, this]

/-- La divergencia es al menos el logaritmo del cociente entre el total y el soporte. -/
lemma entropy_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) (p0 : ∀ w, 0 ≤ p w)
    (p1 : ∑ w, p w = 1) (S : Finset Ω) (hS : ∀ w, w ∉ S → p w = 0) {M : ℝ} (hM : 0 < M) :
    Real.logb 2 (M / S.card) ≤ ∑ w, p w * Real.logb 2 (p w / M⁻¹) := by
  have sumS : ∑ w ∈ S, p w = 1 := by
    rw [← p1]; exact sum_subset (subset_univ _) fun w _ hw => hS w hw
  have c0 : (0 : ℝ) < S.card := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h] at sumS; simp at sumS
    · exact_mod_cast card_pos.2 h
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pt : ∀ w, p w * Real.log (M / S.card) + (p w - if w ∈ S then (S.card : ℝ)⁻¹ else 0) ≤
      p w * Real.log (p w / M⁻¹) := by
    intro w
    rcases (p0 w).eq_or_lt with h | h
    · rw [← h]; split_ifs
      · have := inv_pos.2 c0; simp
      · simp
    · have hw : w ∈ S := by by_contra hc; exact h.ne' (hS w hc)
      have e : p w / M⁻¹ = (M / S.card) * (p w * S.card) := by field_simp
      rw [e, Real.log_mul (by positivity) (by positivity), mul_add, ite_eq_left hw]
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < p w * S.card by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have h3 : p w * (1 - (p w * S.card)⁻¹) = p w - (S.card : ℝ)⁻¹ := by field_simp
      linarith
  have tot := sum_le_sum fun w (_ : w ∈ (univ : Finset Ω)) => pt w
  rw [sum_add_distrib, ← sum_mul, p1, sum_sub_distrib, p1, sum_ite_mem, univ_inter, sum_const,
    nsmul_eq_mul, mul_inv_cancel₀ c0.ne', one_mul, sub_self, add_zero] at tot
  simp only [Real.logb, ← mul_div_assoc]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right tot l2.le

/-- Datos que determinan una ventana correcta: la pista `A`, las lecturas anteriores al plazo y las
dos palabras correctas posteriores. -/
abbrev Code (L T : ℕ) :=
  (Icc (-(L : ℤ)) L → Bool) × (Fin T → Bool) × (Fin T → Bool) × List Bool × List Bool

omit [DecidableEq V] in
/-- Recuento de las ventanas con probabilidad positiva. -/
lemma support_card (q : V) (T : ℕ) (ν : Measure Conf) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ω ∂ν, Correct f g q T ω) {C₀ C₁ μ₀ μ₁ : ℝ} (hC₀ : 1 ≤ C₀) (hμ₀ : 1 ≤ μ₀)
    (h₀ : ∀ m v, ((words f g false m v).card : ℝ) ≤ C₀ * μ₀ ^ m)
    (h₁ : ∀ m v, ((words f g true m v).card : ℝ) ≤ C₁ * μ₁ ^ m) (L : ℕ) (hL : T ≤ L) :
    (((univ : Finset (Win L)).filter fun w => marg ν L w ≠ 0).card : ℝ) ≤
      2 ^ (2 * L + 1) * (2 ^ T * 2 ^ T *
        ((Fintype.card V * (C₀ * μ₀ ^ (L + 1 - T))) * (Fintype.card V * (C₁ * μ₁ ^ (L + 1 - T))))) := by
  classical
  set m := L + 1 - T with hm
  set Sup := (univ : Finset (Win L)).filter fun w => marg ν L w ≠ 0 with hSup
  have ex : ∀ w ∈ Sup, ∃ ω, restr L ω = w ∧ Correct f g q T ω := by
    intro w hw
    by_contra hc; push Not at hc
    apply (mem_filter.1 hw).2
    have : restr L ⁻¹' {w} ⊆ {ω | ¬ Correct f g q T ω} := fun ω hω => hc ω hω
    have h0 : ν (restr L ⁻¹' {w}) = 0 := measure_mono_null this hν
    simp [marg, Measure.real, h0]
  choose! ω hω hcor using ex
  let U : Bool → Finset (List Bool) := fun law => univ.biUnion fun v => words f g law m v
  let Φ : Win L → Code L T := fun w =>
    (w.1, fun t => reading false (ω w) t, fun t => reading true (ω w) t,
      (List.range m).map (fun s => reading false (ω w) (T + s)),
      (List.range m).map (fun s => reading true (ω w) (T + s)))
  have maps : ∀ w ∈ Sup, Φ w ∈ (univ ×ˢ univ ×ˢ univ ×ˢ U false ×ˢ U true : Finset (Code L T)) := by
    intro w hw
    have hU : ∀ law, (List.range m).map (fun s => reading law (ω w) (T + s)) ∈ U law := by
      intro law
      refine mem_biUnion.2 ⟨state f q (reading law (ω w)) T, mem_univ _, ?_⟩
      refine mem_words law m _ _ fun t _ => ?_
      rw [← state_add]
      exact hcor w hw law (T + t) (by omega)
    simp only [mem_product, mem_univ, true_and]
    exact ⟨hU false, hU true⟩
  have inj : Set.InjOn Φ Sup := by
    intro w hw w' hw' he
    simp only [Φ, Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3, e4, e5⟩ := he
    have rd : ∀ t, t ≤ L → reading false (ω w) t = reading false (ω w') t ∧
        reading true (ω w) t = reading true (ω w') t := by
      intro t ht
      by_cases htT : t < T
      · exact ⟨congrFun e2 ⟨t, htT⟩, congrFun e3 ⟨t, htT⟩⟩
      · obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
        have hs : s ∈ List.range m := List.mem_range.2 (by omega)
        exact ⟨List.map_inj_left.1 e4 s hs, List.map_inj_left.1 e5 s hs⟩
    have hA : ∀ j (hj : j ∈ Icc (-(L : ℤ)) L), (ω w).1 j = (ω w').1 j := by
      intro j hj
      have a := congrFun (congrArg Prod.fst (hω w hw)) ⟨j, hj⟩
      have b := congrFun (congrArg Prod.fst (hω w' hw')) ⟨j, hj⟩
      have c := congrFun e1 ⟨j, hj⟩
      simp only [restr] at a b
      rw [a, b, c]
    have hB : ∀ j (hj : j ∈ Icc (-(L : ℤ)) L), (ω w).2 j = (ω w').2 j := by
      intro j hj
      have hj' := mem_Icc.1 hj
      have hA' := hA (-j) (mem_Icc.2 (by omega))
      rcases le_total 0 j with h | h
      · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h
        have := (rd t (by omega)).1
        rw [reading_false, reading_false, hA'] at this
        exact Bool.xor_right_inj.1 this
      · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
        obtain rfl : j = -(t : ℤ) := by omega
        have := (rd t (by omega)).2
        rw [neg_neg] at hA'
        rw [reading_true, reading_true, hA'] at this
        exact Bool.xor_right_inj.1 this
    rw [← hω w hw, ← hω w' hw']
    exact Prod.ext (funext fun j => hA j j.2) (funext fun j => hB j j.2)
  have cU : ∀ (law : Bool) (C μ : ℝ), (∀ v, ((words f g law m v).card : ℝ) ≤ C * μ ^ m) →
      ((U law).card : ℝ) ≤ Fintype.card V * (C * μ ^ m) := by
    intro law C μ hb
    have h1 : ((U law).card : ℝ) ≤ ∑ v, ((words f g law m v).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine h1.trans ((sum_le_sum fun v _ => hb v).trans ?_)
    simp
  have h1 := card_le_card_of_injOn Φ maps inj
  simp only [card_product, card_univ] at h1
  have e1 : Fintype.card (Icc (-(L : ℤ)) L → Bool) = 2 ^ (2 * L + 1) := by
    have : ((L : ℤ) + 1 + (L : ℤ)).toNat = 2 * L + 1 := by omega
    simp [this]
  have e2 : Fintype.card (Fin T → Bool) = 2 ^ T := by simp
  rw [e1, e2] at h1
  have h2 : (Sup.card : ℝ) ≤ 2 ^ (2 * L + 1) *
      (2 ^ T * (2 ^ T * ((U false).card * (U true).card))) := by exact_mod_cast h1
  refine h2.trans ?_
  have h3 := mul_le_mul (cU false C₀ μ₀ (h₀ m)) (cU true C₁ μ₁ (h₁ m)) (by positivity)
    (by positivity)
  rw [mul_assoc (2 ^ T : ℝ)]
  gcongr

/-- Densidad propuesta en la sección 6. -/
noncomputable def δ (n : ℕ) : ℝ := 1 - Real.logb 2 (h ((n + 1) / 2) * h ((n + 2) / 2)) / 2

/-- Cota cuando todos los estados son alcanzables. -/
theorem bound_trans (hf : ∀ r, Function.Bijective fun v => f v r) (ht : Trans f) {n : ℕ}
    (hn : Fintype.card V ≤ n) (q : V) (T : ℕ) (ν : Measure Conf) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ω ∂ν, Correct f g q T ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, δ n - ε ≤ D ν L / (2 * L + 1) := by
  classical
  -- ambos colores aparecen
  have hcol : ∀ i, ∃ v r, g v r = i := by
    obtain ⟨ω, hω⟩ := hν.exists
    exact fun i => ⟨_, _, hω i T le_rfl⟩
  have hcol' : ∀ i, ∃ v r, g v r ≠ i := by
    intro i; obtain ⟨v, r, hv⟩ := hcol (!i)
    exact ⟨v, r, by rw [hv]; cases i <;> simp⟩
  set a := h (K g false) with ha
  set b := h (K g true) with hb
  set H := h ((n + 1) / 2) * h ((n + 2) / 2) with hH
  have a1 : 1 ≤ a := one_le_h (one_le_K (hcol _))
  have b1 : 1 ≤ b := one_le_h (one_le_K (hcol _))
  have abH : a * b ≤ H :=
    h_prod_le (one_le_K (hcol _)) (one_le_K (hcol _)) ((K_add_le g).trans (by omega))
  have H1 : 1 ≤ H := by nlinarith
  -- tasas algo mayores que las óptimas
  set c : ℝ := 2 ^ (ε / 2) with hc
  have c1 : 1 < c := Real.one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨C₀, hC₀, hw₀⟩ := growth hf ht false (hcol _) (hcol' _) (show a < a * c by nlinarith)
  obtain ⟨C₁, hC₁, hw₁⟩ := growth hf ht true (hcol _) (hcol' _) (show b < b * c by nlinarith)
  set N : ℝ := ((Fintype.card V : ℕ) : ℝ) with hN
  have N1 : 1 ≤ N := by
    have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨q⟩
    rw [hN]; exact_mod_cast this
  set B : ℝ := 2 ^ T * 2 ^ T * (N * C₀ * (N * C₁)) with hB
  have B0 : 0 < B := by positivity
  set l := Real.logb 2 H with hl
  have l0 : 0 ≤ l := Real.logb_nonneg (by norm_num) H1
  set β := Real.logb 2 B with hβ
  have lc : Real.logb 2 c = ε / 2 := Real.logb_rpow (by norm_num) (by norm_num)
  have cpos : 0 < c := by linarith
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge ((l / 2 + β + ε) / ε)
  filter_upwards [eventually_ge_atTop (max T L₀)] with L hL
  have hTL : T ≤ L := (le_max_left _ _).trans hL
  have hLL : ((L₀ : ℕ) : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
  have hεL : l / 2 + β + ε ≤ ε * L := by
    have := (div_le_iff₀ hε).1 (hL₀.trans hLL); linarith
  -- recuento
  have hcard := support_card q T ν hν (C₀ := C₀) (C₁ := C₁) hC₀
    (show 1 ≤ a * c by nlinarith) hw₀ hw₁ L hTL
  set Sup := (univ : Finset (Win L)).filter fun w => marg ν L w ≠ 0 with hSup
  have mono : ∀ y : ℝ, 1 ≤ y → y ^ (L + 1 - T) ≤ y ^ (L + 1) := fun y hy =>
    pow_le_pow_right₀ hy (by omega)
  have hcard' : (Sup.card : ℝ) ≤ 2 ^ (2 * L + 1) * (B * (H * (c * c)) ^ (L + 1)) := by
    refine hcard.trans ?_
    have e : 2 ^ T * 2 ^ T * ((N * (C₀ * (a * c) ^ (L + 1 - T))) * (N * (C₁ * (b * c) ^ (L + 1 - T))))
        = B * ((a * b) * (c * c)) ^ (L + 1 - T) := by
      rw [hB, show a * b * (c * c) = (a * c) * (b * c) by ring, mul_pow (a * c)]; ring
    rw [e]
    have h1 : (a * b) * (c * c) ≤ H * (c * c) := mul_le_mul_of_nonneg_right abH (by positivity)
    have h2 : 1 ≤ H * (c * c) := by nlinarith [mul_pos cpos cpos]
    have h3 := (pow_le_pow_left₀ (by positivity) h1 (L + 1 - T)).trans (mono _ h2)
    gcongr
  -- la marginal es una probabilidad
  have p0 : ∀ w, 0 ≤ marg ν L w := fun w => measureReal_nonneg
  have p1 : ∑ w, marg ν L w = 1 := by
    have h1 := sum_measureReal_preimage_singleton (μ := ν) (univ : Finset (Win L))
      (f := restr L) (fun y _ => measurable_restr L (measurableSet_singleton y))
    simpa [marg] using h1
  have hent := entropy_bound (marg ν L) p0 p1 Sup
    (fun w hw => by by_contra hc; exact hw (mem_filter.2 ⟨mem_univ _, hc⟩))
    (M := (Fintype.card (Win L) : ℝ)) (by exact_mod_cast Fintype.card_pos)
  have Spos : (0 : ℝ) < Sup.card := by
    have : Sup.Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty] at hc
      have h1 : ∀ w, marg ν L w = 0 := fun w => by
        by_contra hw
        have : w ∈ Sup := mem_filter.2 ⟨mem_univ _, hw⟩
        rw [hc] at this; simp at this
      simp [h1] at p1
    exact_mod_cast card_pos.2 this
  have hM : (Fintype.card (Win L) : ℝ) = 2 ^ (2 * L + 1) * 2 ^ (2 * L + 1) := by
    rw [card_win]; push_cast; ring
  have hD : (2 * L + 1 : ℝ) - β - (L + 1) * (l + ε) ≤ D ν L := by
    refine le_trans ?_ hent
    have h1 : (2 : ℝ) ^ (2 * L + 1) / (B * (H * (c * c)) ^ (L + 1)) ≤
        (Fintype.card (Win L) : ℝ) / Sup.card := by
      rw [hM, div_le_div_iff₀ (by positivity) Spos]
      calc (2 : ℝ) ^ (2 * L + 1) * Sup.card
          ≤ 2 ^ (2 * L + 1) * (2 ^ (2 * L + 1) * (B * (H * (c * c)) ^ (L + 1))) := by gcongr
        _ = _ := by ring
    refine le_trans (le_of_eq ?_) (Real.logb_le_logb_of_le (by norm_num) (by positivity) h1)
    have H0 : H ≠ 0 := by linarith
    have hl2 : Real.logb 2 ((2 : ℝ) ^ (2 * L + 1)) = 2 * L + 1 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
    rw [Real.logb_div (by positivity) (by positivity), hl2, Real.logb_mul B0.ne' (by positivity),
      Real.logb_pow, Real.logb_mul H0 (by positivity), Real.logb_mul cpos.ne' cpos.ne', lc]
    push_cast; ring
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hD
  have : δ n = 1 - l / 2 := rfl
  rw [this]
  nlinarith

/-! ### Restricción a los estados alcanzables y teorema final -/

inductive Reach {V : Type*} (f : V → Bool → V) (q : V) : V → Prop
  | base : Reach f q q
  | step {v : V} (r : Bool) : Reach f q v → Reach f q (f v r)

/-- **Cota inferior de la sección 6.** Una máquina de `n` estados, preparada en `q` y con ambas
actualizaciones biyectivas, identifica las dos leyes desde un plazo común `T` con probabilidad uno.
Entonces, para todo `ε > 0`, la divergencia por celda supera `δ n - ε` en toda ventana grande. -/
theorem density_lower_bound {n : ℕ} (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool)
    (hf : ∀ r, Function.Bijective fun v => f v r) (q : Fin n) (T : ℕ)
    (ν : Measure Conf) [IsProbabilityMeasure ν] (hν : ∀ᵐ ω ∂ν, Correct f g q T ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, δ n - ε ≤ D ν L / (2 * L + 1) := by
  classical
  let R := {v // Reach f q v}
  let f' : R → Bool → R := fun v r => ⟨f v.1 r, v.2.step r⟩
  let g' : R → Bool → Bool := fun v r => g v.1 r
  let q' : R := ⟨q, .base⟩
  have hf' : ∀ r, Function.Bijective fun v => f' v r := fun r =>
    Finite.injective_iff_bijective.1 fun a b hab =>
      Subtype.ext ((hf r).1 (congrArg Subtype.val hab))
  have ht : Trans f' := by
    intro J hJ hcl
    have back : ∀ v r, f' v r ∈ J → v ∈ J := by
      intro v r hv
      have h1 : J.image (fun v => f' v r) = J :=
        eq_of_subset_of_card_le (image_subset_iff.2 fun v hv => hcl v hv r)
          (card_image_of_injective J (hf' r).1).ge
      rw [← h1] at hv
      obtain ⟨w, hw, he⟩ := mem_image.1 hv
      exact (hf' r).1 he ▸ hw
    have toq : ∀ v (hv : Reach f q v), (⟨v, hv⟩ : R) ∈ J → q' ∈ J := by
      intro v hv
      induction hv with
      | base => exact id
      | step r hv ih => exact fun hm => ih (back ⟨_, hv⟩ r hm)
    obtain ⟨⟨v, hv⟩, hvJ⟩ := hJ
    have hq := toq v hv hvJ
    have all : ∀ v (hv : Reach f q v), (⟨v, hv⟩ : R) ∈ J := by
      intro v hv
      induction hv with
      | base => exact hq
      | step r hv ih => exact hcl _ ih r
    exact eq_univ_of_forall fun v => all v.1 v.2
  have hst : ∀ r t, (state f' q' r t).1 = state f q r t := by
    intro r t; induction t with
    | zero => rfl
    | succ t ih => show f (state f' q' r t).1 (r t) = _; rw [ih]; rfl
  have hν' : ∀ᵐ ω ∂ν, Correct f' g' q' T ω := by
    filter_upwards [hν] with ω hω law t ht
    show g (state f' q' (reading law ω) t).1 _ = law
    rw [hst]; exact hω law t ht
  exact bound_trans hf' ht ((Fintype.card_subtype_le _).trans (by simp)) q' T ν hν' hε

/-- La misma cota como límite inferior. -/
theorem density_liminf {n : ℕ} (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool)
    (hf : ∀ r, Function.Bijective fun v => f v r) (q : Fin n) (T : ℕ)
    (ν : Measure Conf) [IsProbabilityMeasure ν] (hν : ∀ᵐ ω ∂ν, Correct f g q T ω) :
    ((δ n : ℝ) : EReal) ≤ liminf (fun L : ℕ => ((D ν L / (2 * L + 1) : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  induction c with
  | bot => exact bot_le
  | top => simp at hc
  | coe c =>
    have hc' : c < δ n := by exact_mod_cast hc
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [density_lower_bound f g hf q T ν hν (sub_pos.2 hc')] with L hL
    have : c ≤ D ν L / (2 * L + 1) := by linarith
    exact_mod_cast this

end E10

#print axioms E10.spectral
#print axioms E10.density_lower_bound
#print axioms E10.density_liminf
