/-
E10 · Densidad mínima para memoria preparada reversible (sección 6) y umbral de cuatro estados
Lean 4.37.1 con Mathlib 4.37.1. Desde lean/: lake exe cache get && lake build E10

Una máquina fija de n ≥ 1 estados arranca en un estado q. Cada lectura actúa sobre la memoria por
una permutación, también la de t = 0. La preparación ν es cualquier probabilidad sobre la cadena
infinita de E8. Con probabilidad uno la estimación es correcta bajo ambas leyes desde algún
instante T. Se tratan dos contratos: T fijo, o T dependiente de la configuración y sin cota. En
los dos, el menor límite inferior posible de la divergencia por celda en [-L, L] es
  δ n = 1 − ½ log₂ (h ⌊(n+1)/2⌋ · h ⌈(n+1)/2⌉),   h k = 2 cos (π/(2k+1)).

Enunciados principales:
  density_lower_bound, density_liminf   nadie baja de δ n
  density_attained                      una máquina concreta tiene densidad límite δ n con T = 1
  density_isLeast                       δ n es el mínimo con plazo fijo
  density_lower_bound_eventual, density_liminf_eventual, density_isLeast_eventual
                                        lo mismo con plazo aleatorio
  δ_asymptotic                          n² δ n → π² / (2 ln 2)
  δ_doubling                            δ n / δ (2n) → 4
  δ_tendsto_zero, δ_pos                 δ n → 0, y δ n > 0 para todo n ≥ 1
Sin exigir actualizaciones biyectivas:
  three_states                          con n ≤ 3 la densidad es al menos 1/2 − log₂ 7 / 6 > 0
  four_states                           con n ≥ 4 hay una preparación de divergencia acotada
  threshold                             densidad cero posible si y solo si n ≥ 4

Cota inferior: lecturas a partir de las leyes, recuento de ventanas, cota de entropía por el
soporte, lema espectral por sumas parciales y reparto óptimo de estados. El plazo fijo sale como
caso particular del aleatorio: se toma T con probabilidad de acierto casi uno, se cuentan solo las
ventanas compatibles con acertar desde T y el resto rebaja la cota en un bit como máximo. En lugar
de un vector de Perron se usa un vector con μ x ≤ M x, obtenido por compacidad. El reparto óptimo
sale del producto de cosenos, sin derivadas.

Construcción: la pista A es uniforme y B se ajusta a las lecturas prescritas. Estas salen de
monedas independientes, una por ley, instante y estado, con probabilidades dadas por el vector
propio (`attain` vale para cualquier máquina con vectores así). Basta acotar la probabilidad de
cada ventana, sin calcular la divergencia exacta.

Umbral: con tres estados o menos, desde los estados alcanzables una de las leyes nunca queda a salvo
de errores. De cada bloque de tres lecturas admite a lo sumo 7 de las 8 palabras.

No se formalizan los casos con arranque arbitrario, los óptimos de dos y tres estados con
actualización libre (1/2 y (1 − log₂ φ)/2), ni las cifras que la nota da para tamaños concretos.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.ProductMeasure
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

lemma marg_sum (ν : Measure Conf) [IsProbabilityMeasure ν] (L : ℕ) : ∑ w, marg ν L w = 1 := by
  have h1 := sum_measureReal_preimage_singleton (μ := ν) (univ : Finset (Win L))
    (f := restr L) (fun y _ => measurable_restr L (measurableSet_singleton y))
  simpa [marg] using h1

/-- La parte `S` del espacio, con probabilidad `s`, aporta al menos `s log₂ (M / |S|) - 1` bits.
Si `S` tiene toda la probabilidad, es la cota por el tamaño del soporte menos un bit. -/
lemma entropy_partial {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) (p0 : ∀ w, 0 ≤ p w)
    (p1 : ∑ w, p w = 1) (S : Finset Ω) (hS : S.Nonempty) :
    (∑ w ∈ S, p w) * Real.logb 2 (Fintype.card Ω / S.card) - 1 ≤
      ∑ w, p w * Real.logb 2 (p w / (Fintype.card Ω : ℝ)⁻¹) := by
  set M : ℝ := ((Fintype.card Ω : ℕ) : ℝ) with hM
  have c0 : (0 : ℝ) < S.card := by exact_mod_cast card_pos.2 hS
  have M0 : 0 < M := c0.trans_le (by rw [hM]; exact_mod_cast card_le_univ S)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- comparación con `1 / (2 |S|)` dentro de `S` y `1 / (2 M)` fuera
  have pt : ∀ w, (if w ∈ S then p w else 0) * Real.log (M / S.card) - p w * Real.log 2 +
      (p w - ((if w ∈ S then (2 * S.card : ℝ)⁻¹ else 0) + (2 * M)⁻¹)) ≤
        p w * Real.log (p w / M⁻¹) := by
    intro w
    have i1 : 0 < (2 * (S.card : ℝ))⁻¹ := by positivity
    have i2 : 0 < (2 * M)⁻¹ := by positivity
    rcases (p0 w).eq_or_lt with h | h
    · rw [← h]; split_ifs <;> simp only [zero_mul] <;> linarith
    · have gen : ∀ x : ℝ, 0 < x → p w * Real.log (x * M) + (p w - x) ≤
          p w * Real.log (p w / M⁻¹) := by
        intro x hx
        have e : Real.log (p w / M⁻¹) = Real.log (x * M) + Real.log (p w / x) := by
          rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
        rw [e, mul_add]
        have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < p w / x by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 h.le
        have h3 : p w * (1 - (p w / x)⁻¹) = p w - x := by field_simp
        linarith
      split_ifs with hw
      · have h1 := gen _ i1
        have e : (2 * (S.card : ℝ))⁻¹ * M = M / S.card / 2 := by field_simp
        rw [e, Real.log_div (by positivity) (by norm_num)] at h1
        linarith
      · have h1 := gen _ i2
        have e : (2 * M)⁻¹ * M = 1 / 2 := by field_simp
        rw [e, Real.log_div (by norm_num) (by norm_num), Real.log_one] at h1
        linarith
  have tot := sum_le_sum fun w (_ : w ∈ (univ : Finset Ω)) => pt w
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, p1,
    sum_ite_mem, sum_ite_mem, univ_inter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_univ, ← hM] at tot
  have e1 : (S.card : ℝ) * (2 * (S.card : ℝ))⁻¹ = 1 / 2 := by field_simp
  have e2 : M * (2 * M)⁻¹ = 1 / 2 := by field_simp
  rw [e1, e2] at tot
  simp only [Real.logb, ← mul_div_assoc]
  rw [← sum_div, le_div_iff₀ l2, sub_mul, div_mul_cancel₀ _ l2.ne']
  linarith

/-- Datos que determinan una ventana correcta: la pista `A`, las lecturas anteriores al plazo y las
dos palabras correctas posteriores. -/
abbrev Code (L T : ℕ) :=
  (Icc (-(L : ℤ)) L → Bool) × (Fin T → Bool) × (Fin T → Bool) × List Bool × List Bool

/-- Ventanas compatibles con acertar desde `T`. -/
noncomputable def good {V : Type*} (f : V → Bool → V) (g : V → Bool → Bool) (q : V) (T L : ℕ) :
    Finset (Win L) :=
  open Classical in univ.filter fun w => ∃ ω, restr L ω = w ∧ Correct f g q T ω

lemma restr_mem_good {V : Type*} {f : V → Bool → V} {g : V → Bool → Bool} {q : V} {T : ℕ}
    {ω : Conf} (hω : Correct f g q T ω) (L : ℕ) : restr L ω ∈ good f g q T L := by
  classical
  unfold good; exact mem_filter.2 ⟨mem_univ _, ω, rfl, hω⟩

/-- Lecturas de la ley `law` en los instantes `T, …, T + m - 1`. -/
def wordFrom (T m : ℕ) (law : Bool) (ω : Conf) : List Bool :=
  (List.range m).map fun s => reading law ω (T + s)

/-- Si las dos palabras posteriores al plazo están siempre en `U`, las ventanas compatibles son a
lo sumo las elecciones de la pista `A`, de las lecturas anteriores y de un elemento de `U`. -/
lemma good_card_le {V : Type*} {f : V → Bool → V} {g : V → Bool → Bool} (q : V) (T L : ℕ)
    (U : Finset (List Bool × List Bool))
    (hU : ∀ ω, Correct f g q T ω →
      (wordFrom T (L + 1 - T) false ω, wordFrom T (L + 1 - T) true ω) ∈ U) :
    ((good f g q T L).card : ℝ) ≤ 2 ^ (2 * L + 1) * (2 ^ T * 2 ^ T * U.card) := by
  classical
  set m := L + 1 - T with hm
  set Sup := good f g q T L with hSup
  have ex : ∀ w ∈ Sup, ∃ ω, restr L ω = w ∧ Correct f g q T ω := fun w hw => by
    simpa [hSup, good] using hw
  choose! ω hω hcor using ex
  let Φ : Win L → Code L T := fun w =>
    (w.1, fun t => reading false (ω w) t, fun t => reading true (ω w) t,
      wordFrom T m false (ω w), wordFrom T m true (ω w))
  have maps : ∀ w ∈ Sup, Φ w ∈ (univ ×ˢ univ ×ˢ univ ×ˢ U : Finset (Code L T)) := by
    intro w hw
    simp only [mem_product, mem_univ, true_and]
    exact hU _ (hcor w hw)
  have inj : Set.InjOn Φ Sup := by
    intro w hw w' hw' he
    simp only [Φ, wordFrom, Prod.mk.injEq] at he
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
  have h1 := card_le_card_of_injOn Φ maps inj
  simp only [card_product, card_univ] at h1
  have e1 : Fintype.card (Icc (-(L : ℤ)) L → Bool) = 2 ^ (2 * L + 1) := by
    have : ((L : ℤ) + 1 + (L : ℤ)).toNat = 2 * L + 1 := by omega
    simp [this]
  have e2 : Fintype.card (Fin T → Bool) = 2 ^ T := by simp
  rw [e1, e2] at h1
  have h2 : (Sup.card : ℝ) ≤ 2 ^ (2 * L + 1) * (2 ^ T * (2 ^ T * U.card)) := by exact_mod_cast h1
  rwa [mul_assoc (2 ^ T : ℝ)]

lemma wordFrom_mem {V : Type*} {f : V → Bool → V} {g : V → Bool → Bool} {q : V} {T m : ℕ}
    {i law : Bool} {ω : Conf}
    (h : ∀ t, T ≤ t → g (state f q (reading law ω) t) (reading law ω t) = i) :
    wordFrom T m law ω ∈ words f g i m (state f q (reading law ω) T) :=
  mem_words i m _ _ fun t _ => by rw [← state_add]; exact h (T + t) (by omega)

omit [DecidableEq V] in
/-- Recuento de las ventanas compatibles con acertar desde `T`. -/
lemma good_card (q : V) (T : ℕ) {C₀ C₁ μ₀ μ₁ : ℝ} (hC₀ : 1 ≤ C₀) (hμ₀ : 1 ≤ μ₀)
    (h₀ : ∀ m v, (∃ r, state f q r T = v) → ((words f g false m v).card : ℝ) ≤ C₀ * μ₀ ^ m)
    (h₁ : ∀ m v, (∃ r, state f q r T = v) → ((words f g true m v).card : ℝ) ≤ C₁ * μ₁ ^ m) (L : ℕ) :
    ((good f g q T L).card : ℝ) ≤
      2 ^ (2 * L + 1) * (2 ^ T * 2 ^ T *
        ((Fintype.card V * (C₀ * μ₀ ^ (L + 1 - T))) * (Fintype.card V * (C₁ * μ₁ ^ (L + 1 - T))))) := by
  classical
  set m := L + 1 - T with hm
  let R : Finset V := univ.filter fun v => ∃ r, state f q r T = v
  let U : Bool → Finset (List Bool) := fun law => R.biUnion fun v => words f g law m v
  have cU : ∀ (law : Bool) (C μ : ℝ), 0 ≤ C * μ ^ m →
      (∀ v, (∃ r, state f q r T = v) → ((words f g law m v).card : ℝ) ≤ C * μ ^ m) →
      ((U law).card : ℝ) ≤ Fintype.card V * (C * μ ^ m) := by
    intro law C μ h0 hb
    have h1 : ((U law).card : ℝ) ≤ ∑ v ∈ R, ((words f g law m v).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine h1.trans ((sum_le_sum fun v hv => hb v (mem_filter.1 hv).2).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ R) h0
  have pos₁ : 0 ≤ C₁ * μ₁ ^ m :=
    (Nat.cast_nonneg _).trans (h₁ m (state f q (fun _ => false) T) ⟨_, rfl⟩)
  have h2 := good_card_le (f := f) (g := g) q T L (U false ×ˢ U true) fun ω hω =>
    mem_product.2 ⟨mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, _, rfl⟩, wordFrom_mem (hω false)⟩,
      mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, _, rfl⟩, wordFrom_mem (hω true)⟩⟩
  refine h2.trans ?_
  have h3 := mul_le_mul (cU false C₀ μ₀ (by positivity) (h₀ m)) (cU true C₁ μ₁ pos₁ (h₁ m)) (by positivity)
    (by positivity)
  rw [card_product]; push_cast
  gcongr

/-- Si las ventanas compatibles son a lo sumo `2 ^ (2 L + 1) B H ^ (L + 1)`, el logaritmo del
cociente entre el total y ellas crece al menos como `(1 - log₂ H / 2) (2 L + 1)`. -/
lemma log_count {G : ℕ → ℝ} {B H : ℝ} (hB : 0 < B) (hH : 1 ≤ H) {L₁ : ℕ}
    (hG0 : ∀ L, 0 < G L) (hG : ∀ L, L₁ ≤ L → G L ≤ 2 ^ (2 * L + 1) * (B * H ^ (L + 1)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop,
      (1 - Real.logb 2 H / 2 - ε) * (2 * L + 1) ≤ Real.logb 2 (Fintype.card (Win L) / G L) := by
  set l := Real.logb 2 H with hl
  set β := Real.logb 2 B with hβ
  have H0 : 0 < H := by linarith
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge ((l / 2 + β) / ε)
  filter_upwards [eventually_ge_atTop (max L₁ L₀)] with L hL
  have hLL : ((L₀ : ℕ) : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
  have hεL : l / 2 + β ≤ ε * L := by
    have := (div_le_iff₀ hε).1 (hL₀.trans hLL); linarith
  have hM : (Fintype.card (Win L) : ℝ) = 2 ^ (2 * L + 1) * 2 ^ (2 * L + 1) := by
    rw [card_win]; push_cast; ring
  have h1 : (2 : ℝ) ^ (2 * L + 1) / (B * H ^ (L + 1)) ≤ (Fintype.card (Win L) : ℝ) / G L := by
    rw [hM, div_le_div_iff₀ (by positivity) (hG0 L)]
    calc (2 : ℝ) ^ (2 * L + 1) * G L
        ≤ 2 ^ (2 * L + 1) * (2 ^ (2 * L + 1) * (B * H ^ (L + 1))) :=
          mul_le_mul_of_nonneg_left (hG L ((le_max_left _ _).trans hL)) (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (Real.logb_le_logb_of_le (by norm_num) (by positivity) h1)
  have hl2 : Real.logb 2 ((2 : ℝ) ^ (2 * L + 1)) = 2 * L + 1 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  rw [Real.logb_div (by positivity) (by positivity), hl2, Real.logb_mul hB.ne' (by positivity),
    Real.logb_pow, ← hl, ← hβ]
  push_cast
  nlinarith

/-- Densidad mínima de la sección 6. -/
noncomputable def δ (n : ℕ) : ℝ := 1 - Real.logb 2 (h ((n + 1) / 2) * h ((n + 2) / 2)) / 2

omit [DecidableEq V] in
/-- Recuento asintótico cuando todos los estados son alcanzables. No interviene la preparación. -/
theorem count_trans (hf : ∀ r, Function.Bijective fun v => f v r) (ht : Trans f) {n : ℕ}
    (hn : Fintype.card V ≤ n) (q : V) (T : ℕ)
    (hT : ∃ ω, Correct f g q T ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (δ n - ε) * (2 * L + 1) ≤
      Real.logb 2 (Fintype.card (Win L) / (good f g q T L).card) := by
  classical
  -- ambos colores aparecen
  have hcol : ∀ i, ∃ v r, g v r = i := by
    obtain ⟨ω, hω⟩ := hT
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
  have lc : Real.logb 2 c = ε / 2 := Real.logb_rpow (by norm_num) (by norm_num)
  have cpos : 0 < c := by linarith
  have H2 : 1 ≤ H * (c * c) := by nlinarith [mul_pos cpos cpos]
  have hcard : ∀ L, T ≤ L →
      ((good f g q T L).card : ℝ) ≤ 2 ^ (2 * L + 1) * (B * (H * (c * c)) ^ (L + 1)) := by
    intro L hTL
    have hcard := good_card q T (C₀ := C₀) (C₁ := C₁) hC₀
      (show 1 ≤ a * c by nlinarith) (fun m v _ => hw₀ m v) (fun m v _ => hw₁ m v) L
    refine hcard.trans ?_
    have e : 2 ^ T * 2 ^ T * ((N * (C₀ * (a * c) ^ (L + 1 - T))) * (N * (C₁ * (b * c) ^ (L + 1 - T))))
        = B * ((a * b) * (c * c)) ^ (L + 1 - T) := by
      rw [hB, show a * b * (c * c) = (a * c) * (b * c) by ring, mul_pow (a * c)]; ring
    rw [e]
    have h1 : (a * b) * (c * c) ≤ H * (c * c) := mul_le_mul_of_nonneg_right abH (by positivity)
    have h3 := (pow_le_pow_left₀ (by positivity) h1 (L + 1 - T)).trans
      (pow_le_pow_right₀ H2 (show L + 1 - T ≤ L + 1 by omega))
    gcongr
  have Gpos : ∀ L, (0 : ℝ) < (good f g q T L).card := fun L => by
    obtain ⟨ω, hω⟩ := hT
    exact_mod_cast card_pos.2 ⟨_, restr_mem_good hω L⟩
  have hlog : Real.logb 2 (H * (c * c)) = l + ε := by
    rw [Real.logb_mul (by linarith) (by positivity), Real.logb_mul cpos.ne' cpos.ne', lc]; ring
  filter_upwards [log_count B0 H2 Gpos hcard (half_pos hε)] with L hL
  rw [hlog] at hL
  have : δ n = 1 - l / 2 := rfl
  rw [this]
  refine le_trans (le_of_eq ?_) hL
  ring

/-! ### Restricción a los estados alcanzables y teorema final -/

inductive Reach {V : Type*} (f : V → Bool → V) (q : V) : V → Prop
  | base : Reach f q q
  | step {v : V} (r : Bool) : Reach f q v → Reach f q (f v r)

/-- El recuento vale para cualquier máquina con actualizaciones biyectivas. -/
theorem count_lower {n : ℕ} (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool)
    (hf : ∀ r, Function.Bijective fun v => f v r) (q : Fin n) (T : ℕ)
    (hT : ∃ ω, Correct f g q T ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (δ n - ε) * (2 * L + 1) ≤
      Real.logb 2 (Fintype.card (Win L) / (good f g q T L).card) := by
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
  have hco : ∀ ω, Correct f' g' q' T ω ↔ Correct f g q T ω := by
    intro ω
    refine forall_congr' fun law => forall_congr' fun t => imp_congr_right fun _ => ?_
    show g (state f' q' (reading law ω) t).1 _ = law ↔ _
    rw [hst]
  have hgood : ∀ L, good f' g' q' T L = good f g q T L := fun L => by simp only [good, hco]
  have := count_trans (f := f') (g := g') (n := n) hf' ht ((Fintype.card_subtype_le _).trans (by simp)) q' T
    (hT.imp fun ω => (hco ω).2) hε
  simpa only [hgood] using this

/-- Del recuento a la densidad, con plazo aleatorio. Basta que para cada `T` las ventanas compatibles
sean pocas en escala logarítmica. -/
theorem density_of_count {V : Type*} (f : V → Bool → V) (g : V → Bool → Bool) (q : V) {κ : ℝ}
    (hκ : ∀ T, (∃ ω, Correct f g q T ω) → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
      (κ - ε) * (2 * L + 1) ≤ Real.logb 2 (Fintype.card (Win L) / (good f g q T L).card))
    (ν : Measure Conf) [IsProbabilityMeasure ν] (hν : ∀ᵐ ω ∂ν, ∃ T, Correct f g q T ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, κ - ε ≤ D ν L / (2 * L + 1) := by
  classical
  let F : ℕ → Set Conf := fun T => {ω | Correct f g q T ω}
  have Fmono : Monotone F := fun T T' h ω hω law t ht => hω law t (h.trans ht)
  have Fone : ν (⋃ T, F T) = 1 := by
    have h1 : ∀ᵐ ω ∂ν, ω ∈ ⋃ T, F T := hν.mono fun ω hω => Set.mem_iUnion.2 hω
    exact (measure_congr (eventuallyEqSet_univ.2 h1)).trans measure_univ
  have Flim : Tendsto (fun T => ν.real (F T)) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) Fmono
    rw [Fone] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
    rwa [ENNReal.toReal_one] at h2
  -- un plazo que capta casi toda la probabilidad
  set x := κ - ε / 4 with hx
  set η := min (1 / 2) (ε / (4 * (|x| + 1))) with hη
  have x0 := abs_nonneg x
  have η0 : 0 < η := lt_min (by norm_num) (by positivity)
  have ηx : η * |x| ≤ ε / 4 := by
    have h1 : η * (|x| + 1) ≤ ε / 4 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
      field_simp
    nlinarith
  obtain ⟨T, hTη⟩ := (Flim.eventually_const_lt (show 1 - η < 1 by linarith)).exists
  have hT2 : (0 : ℝ) < ν.real (F T) := by
    have := min_le_left (1 / 2 : ℝ) (ε / (4 * (|x| + 1))); linarith
  have hT1 : ν.real (F T) ≤ 1 := measureReal_le_one
  have hTne : ∃ ω, Correct f g q T ω := by
    by_contra hc
    have : F T = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ω hω => hc ⟨ω, hω⟩
    rw [this] at hT2; simp at hT2
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
  filter_upwards [hκ T hTne (ε / 4) (by positivity),
    eventually_ge_atTop N] with L hL hNL
  have Gne : (good f g q T L).Nonempty := by
    obtain ⟨ω, hω⟩ := hTne
    exact ⟨_, restr_mem_good hω L⟩
  have hent := entropy_partial (marg ν L) (fun _ => measureReal_nonneg) (marg_sum ν L) _ Gne
  have hs : ν.real (F T) ≤ ∑ w ∈ good f g q T L, marg ν L w := by
    have h1 := sum_measureReal_preimage_singleton (μ := ν) (good f g q T L)
      (f := restr L) (fun y _ => measurable_restr L (measurableSet_singleton y))
    simp only [marg]
    rw [h1]
    exact measureReal_mono fun ω hω => restr_mem_good hω L
  set G := Real.logb 2 ((Fintype.card (Win L) : ℝ) / (good f g q T L).card) with hG
  have G0 : 0 ≤ G := by
    refine Real.logb_nonneg (by norm_num) ((one_le_div ?_).2 ?_)
    · exact_mod_cast card_pos.2 Gne
    · exact_mod_cast card_le_univ _
  have W0 : (0 : ℝ) < 2 * L + 1 := by positivity
  have h1 : ν.real (F T) * G - 1 ≤ D ν L :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hs G0) 1).trans hent
  have h2 : ν.real (F T) * (x * (2 * L + 1)) ≤ ν.real (F T) * G :=
    mul_le_mul_of_nonneg_left hL hT2.le
  have h3 : x - ε / 4 ≤ ν.real (F T) * x := by
    have h4 : (1 - ν.real (F T)) * x ≤ η * |x| :=
      (mul_le_mul_of_nonneg_left (le_abs_self x) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) x0)
    linarith
  have h5 : (x - ε / 4) * (2 * L + 1) ≤ ν.real (F T) * x * (2 * L + 1) :=
    mul_le_mul_of_nonneg_right h3 W0.le
  have h6 : 1 ≤ ε * L := by
    have h7 : 1 / ε ≤ (L : ℝ) := hN.trans (by exact_mod_cast hNL)
    have := (div_le_iff₀ hε).1 h7; linarith
  rw [le_div_iff₀ W0]
  have h8 : (κ - ε) * (2 * L + 1) = (x - ε / 4) * (2 * L + 1) - ε / 2 * (2 * L + 1) := by
    rw [hx]; ring
  rw [h8]
  linarith

/-- La misma cota como límite inferior. -/
lemma liminf_of_eventually (ν : Measure Conf) {κ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, κ - ε ≤ D ν L / (2 * L + 1)) :
    (κ : EReal) ≤ liminf (fun L : ℕ => ((D ν L / (2 * L + 1) : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  induction c with
  | bot => exact bot_le
  | top => simp at hc
  | coe c =>
    have hc' : c < κ := by exact_mod_cast hc
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h _ (sub_pos.2 hc')] with L hL
    have : c ≤ D ν L / (2 * L + 1) := by linarith
    exact_mod_cast this

/-- **Cota inferior con plazo aleatorio.** Una máquina de `n` estados, preparada en `q` y con ambas
actualizaciones biyectivas, acierta bajo las dos leyes desde algún instante con probabilidad uno.
Ese instante puede depender de la configuración y no estar acotado. Entonces, para todo `ε > 0`,
la divergencia por celda supera `δ n - ε` en toda ventana grande. -/
theorem density_lower_bound_eventual {n : ℕ} (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool)
    (hf : ∀ r, Function.Bijective fun v => f v r) (q : Fin n)
    (ν : Measure Conf) [IsProbabilityMeasure ν] (hν : ∀ᵐ ω ∂ν, ∃ T, Correct f g q T ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, δ n - ε ≤ D ν L / (2 * L + 1) :=
  density_of_count f g q (fun T hT _ h => count_lower f g hf q T hT h) ν hν hε

/-- **Cota inferior con plazo fijo.** Caso particular en que un mismo `T` sirve para casi toda
configuración. -/
theorem density_lower_bound {n : ℕ} (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool)
    (hf : ∀ r, Function.Bijective fun v => f v r) (q : Fin n) (T : ℕ)
    (ν : Measure Conf) [IsProbabilityMeasure ν] (hν : ∀ᵐ ω ∂ν, Correct f g q T ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, δ n - ε ≤ D ν L / (2 * L + 1) :=
  density_lower_bound_eventual f g hf q ν (hν.mono fun _ h => ⟨T, h⟩) hε

/-- La cota con plazo aleatorio, como límite inferior. -/
theorem density_liminf_eventual {n : ℕ} (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool)
    (hf : ∀ r, Function.Bijective fun v => f v r) (q : Fin n)
    (ν : Measure Conf) [IsProbabilityMeasure ν] (hν : ∀ᵐ ω ∂ν, ∃ T, Correct f g q T ω) :
    ((δ n : ℝ) : EReal) ≤ liminf (fun L : ℕ => ((D ν L / (2 * L + 1) : ℝ) : EReal)) atTop := by
  exact liminf_of_eventually ν fun _ h => density_lower_bound_eventual f g hf q ν hν h

/-- La cota con plazo fijo, como límite inferior. -/
theorem density_liminf {n : ℕ} (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool)
    (hf : ∀ r, Function.Bijective fun v => f v r) (q : Fin n) (T : ℕ)
    (ν : Measure Conf) [IsProbabilityMeasure ν] (hν : ∀ᵐ ω ∂ν, Correct f g q T ω) :
    ((δ n : ℝ) : EReal) ≤ liminf (fun L : ℕ => ((D ν L / (2 * L + 1) : ℝ) : EReal)) atTop :=
  density_liminf_eventual f g hf q ν (hν.mono fun _ h => ⟨T, h⟩)

/-! ### Preparación a partir de un vector propio positivo por ley -/

section
variable {V : Type*}

/-- Moneda con probabilidades `p false` y `p true`. -/
noncomputable def coin (p : Bool → ℝ) : Measure Bool :=
  ENNReal.ofReal (p false) • Measure.dirac false + ENNReal.ofReal (p true) • Measure.dirac true

lemma coin_singleton (p : Bool → ℝ) (r : Bool) : coin p {r} = ENNReal.ofReal (p r) := by
  cases r <;> simp [coin]

lemma coin_prob {p : Bool → ℝ} (h0 : ∀ r, 0 ≤ p r) (h1 : p false + p true = 1) :
    IsProbabilityMeasure (coin p) :=
  ⟨by simp [coin, ← ENNReal.ofReal_add (h0 _) (h0 _), h1]⟩

/-- Una moneda por ley, instante y estado. -/
abbrev Coins (V : Type*) := Bool × ℕ × V → Bool

/-- Estados visitados bajo la ley `i` a partir de `t = 1`. -/
def path (f : V → Bool → V) (v₀ : V) (i : Bool) (c : Coins V) : ℕ → V
  | 0 => v₀
  | t + 1 => f (path f v₀ i c t) (c (i, t, path f v₀ i c t))

/-- Lecturas prescritas bajo la ley `i`. La de `t = 0` es el bit común `b`. -/
def prescribed (f : V → Bool → V) (v₀ : V) (b i : Bool) (c : Coins V) : ℕ → Bool
  | 0 => b
  | t + 1 => c (i, t, path f v₀ i c t)

/-- La pista `A` es libre y `B` se ajusta para producir las lecturas prescritas. -/
def lift (f : V → Bool → V) (v₀ : V) (b : Bool) (x : (ℤ → Bool) × Coins V) : Conf :=
  (x.1, fun j => xor (x.1 (-j)) (if 0 ≤ j then prescribed f v₀ b false x.2 j.toNat
    else prescribed f v₀ b true x.2 (-j).toNat))

lemma reading_lift (f : V → Bool → V) (v₀ : V) (b law : Bool) (x : (ℤ → Bool) × Coins V) (t : ℕ) :
    reading law (lift f v₀ b x) t = prescribed f v₀ b law x.2 t := by
  cases law
  · rw [reading_false]; simp [lift]
  · rw [reading_true]
    rcases t with _ | t
    · simp [lift, prescribed]
    · have : ¬ ((0 : ℤ) ≤ -((t + 1 : ℕ) : ℤ)) := by omega
      simp only [lift, neg_neg, ite_eq_right this, Int.toNat_natCast]
      simp

lemma state_prescribed (f : V → Bool → V) (q : V) (b i : Bool) (c : Coins V) (t : ℕ) :
    state f q (prescribed f (f q b) b i c) (t + 1) = path f (f q b) i c t := by
  induction t with
  | zero => rfl
  | succ t ih => show f (state f q _ (t + 1)) _ = _; rw [ih]; rfl

/-- Los estados de una máquina finita alimentada por bits medibles son medibles. -/
lemma measurable_state {Ω : Type*} [MeasurableSpace Ω] [Countable V] (f : V → Bool → V) (q : V)
    (ρ : Ω → ℕ → Bool) (hρ : ∀ t, Measurable fun ω => ρ ω t) (t : ℕ) :
    ∀ v, MeasurableSet {ω | state f q (ρ ω) t = v} := by
  induction t with
  | zero => intro v; exact MeasurableSet.const (q = v)
  | succ t ih =>
    intro v
    have : {ω | state f q (ρ ω) (t + 1) = v} = ⋃ u, ⋃ r,
        ({ω | state f q (ρ ω) t = u} ∩ (fun ω => ρ ω t) ⁻¹' {r}) ∩ {_ω | f u r = v} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, by rintro ⟨u, r, ⟨rfl, rfl⟩, h⟩; exact h⟩
    rw [this]
    exact .iUnion fun u => .iUnion fun r =>
      ((ih u).inter (hρ t (measurableSet_singleton r))).inter (.const _)

lemma measurableSet_correct [Countable V] (f : V → Bool → V) (g : V → Bool → Bool) (q : V)
    (T : ℕ) : MeasurableSet {ω | Correct f g q T ω} := by
  have hx : Measurable fun z : Bool × Bool => xor z.1 z.2 := measurable_of_countable _
  have hA : ∀ j, Measurable fun ω : Conf => ω.1 j := fun j => by fun_prop
  have hB : ∀ j, Measurable fun ω : Conf => ω.2 j := fun j => by fun_prop
  have hr : ∀ law t, Measurable fun ω => reading law ω t := by
    intro law t
    cases law
    · simp only [reading_false]
      exact hx.comp ((hA _).prodMk (hB _))
    · simp only [reading_true]
      exact hx.comp ((hA _).prodMk (hB _))
  have : {ω | Correct f g q T ω} = ⋂ law, ⋂ t, ⋂ (_ : T ≤ t), ⋃ v, ⋃ r,
      ({ω | state f q (reading law ω) t = v} ∩ (fun ω => reading law ω t) ⁻¹' {r}) ∩
        {_ω | g v r = law} := by
    ext ω
    simp only [Correct, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    refine forall_congr' fun law => forall_congr' fun t => forall_congr' fun _ => ?_
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, by rintro ⟨u, r, ⟨rfl, rfl⟩, h⟩; exact h⟩
  rw [this]
  exact .iInter fun law => .iInter fun t => .iInter fun _ => .iUnion fun v => .iUnion fun r =>
    ((measurable_state f q (reading law) (hr law) t v).inter
      (hr law t (measurableSet_singleton r))).inter (.const _)

lemma measurable_bit [Countable V] (f : V → Bool → V) (v₀ : V) (i : Bool) (t : ℕ) :
    Measurable fun c : Coins V => c (i, t, path f v₀ i c t) := by
  have key : ∀ t, (∀ v, MeasurableSet {c : Coins V | path f v₀ i c t = v}) →
      ∀ r, MeasurableSet {c : Coins V | c (i, t, path f v₀ i c t) = r} := by
    intro t h r
    have : {c : Coins V | c (i, t, path f v₀ i c t) = r} =
        ⋃ v, {c : Coins V | path f v₀ i c t = v} ∩ {c | c (i, t, v) = r} := by
      ext c; simp
    rw [this]
    exact .iUnion fun v => (h v).inter
      ((measurable_pi_apply (X := fun _ : Bool × ℕ × V => Bool) (i, t, v)) (measurableSet_singleton r))
  have hst : ∀ t v, MeasurableSet {c : Coins V | path f v₀ i c t = v} := by
    intro t; induction t with
    | zero => intro v; exact MeasurableSet.const (v₀ = v)
    | succ t ih =>
      intro v
      have : {c : Coins V | path f v₀ i c (t + 1) = v} = ⋃ u, ⋃ r,
          ({c : Coins V | path f v₀ i c t = u} ∩ {c | c (i, t, path f v₀ i c t) = r}) ∩
            {_c | f u r = v} := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, by rintro ⟨u, r, ⟨rfl, rfl⟩, h⟩; exact h⟩
      rw [this]
      exact .iUnion fun u => .iUnion fun r => ((ih u).inter (key t ih r)).inter (.const _)
  exact measurable_to_countable' fun r => key t (hst t) r

lemma measurable_lift [Countable V] (f : V → Bool → V) (v₀ : V) (b : Bool) :
    Measurable (lift f v₀ b) := by
  have hp : ∀ i t, Measurable fun c : Coins V => prescribed f v₀ b i c t := by
    intro i t; cases t with
    | zero => exact measurable_const
    | succ t => exact measurable_bit f v₀ i t
  have hx : Measurable fun z : Bool × Bool => xor z.1 z.2 := measurable_of_countable _
  have hB : ∀ j : ℤ, Measurable fun x : (ℤ → Bool) × Coins V =>
      if 0 ≤ j then prescribed f v₀ b false x.2 j.toNat
      else prescribed f v₀ b true x.2 (-j).toNat := by
    intro j
    split_ifs
    · exact (hp _ _).comp measurable_snd
    · exact (hp _ _).comp measurable_snd
  refine measurable_fst.prodMk (Measurable.of_eval fun j => ?_)
  exact hx.comp (Measurable.prodMk ((measurable_pi_apply (-j)).comp measurable_fst) (hB j))

/-- Si ningún patrón supera la probabilidad `B`, la divergencia es a lo sumo `log₂ (B M)`. -/
lemma entropy_upper {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (p0 : ∀ w, 0 ≤ p w)
    (p1 : ∑ w, p w = 1) {B M : ℝ} (hM : 0 < M) (hB : ∀ w, p w ≤ B) :
    ∑ w, p w * Real.logb 2 (p w / M⁻¹) ≤ Real.logb 2 (B * M) := by
  calc _ ≤ ∑ w, p w * Real.logb 2 (B * M) := by
        refine sum_le_sum fun w _ => ?_
        rcases (p0 w).eq_or_lt with h | h
        · rw [← h]; simp
        · refine mul_le_mul_of_nonneg_left ?_ h.le
          rw [div_inv_eq_mul]
          exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_right (hB w) hM.le)
    _ = _ := by rw [← sum_mul, p1, one_mul]

/-- Probabilidad de leer `r` en el estado `v`, proporcional al peso del destino. -/
noncomputable def weight (f : V → Bool → V) (g : V → Bool → Bool) (i : Bool) (y : V → ℝ) (l : ℝ)
    (v : V) (r : Bool) : ℝ :=
  open Classical in
  if 0 < y v then (if g v r = i then y (f v r) / (l * y v) else 0) else if r = false then 1 else 0

variable [Fintype V] [DecidableEq V]

/-- Si cada ley tiene un vector propio no negativo, positivo en el estado al que lleva el bit
común, hay una preparación correcta desde `t = 1` cuyo coste viene dado por los dos valores. -/
theorem attain (f : V → Bool → V) (g : V → Bool → Bool) (q : V) (b : Bool) (y : Bool → V → ℝ)
    (l : Bool → ℝ) (hl : ∀ i, 0 < l i) (hy : ∀ i v, 0 ≤ y i v)
    (he : ∀ i v, 0 < y i v → op f g i (y i) v = l i * y i v) (hq : ∀ i, 0 < y i (f q b)) :
    ∃ ν : Measure Conf, IsProbabilityMeasure ν ∧ (∀ᵐ ω ∂ν, Correct f g q 1 ω) ∧
      ∃ C : ℝ, ∀ L : ℕ, D ν L ≤ (2 * L + 1) + C - L * Real.logb 2 (l false * l true) := by
  classical
  set v₀ := f q b with hv₀
  let p : Bool → V → Bool → ℝ := fun i => weight f g i (y i) (l i)
  have p0 : ∀ i v r, 0 ≤ p i v r := by
    intro i v r
    simp only [p, weight]
    split_ifs with h1 h2
    · exact div_nonneg (hy _ _) (mul_pos (hl i) h1).le
    all_goals norm_num
  have p1 : ∀ i v, p i v false + p i v true = 1 := by
    intro i v
    simp only [p, weight]
    by_cases h1 : 0 < y i v
    · have h2 := he i v h1
      have h3 := (mul_pos (hl i) h1).ne'
      simp only [op, Fintype.sum_bool] at h2
      simp only [ite_eq_left h1]
      rw [← div_self h3]
      nth_rewrite 3 [← h2]
      rw [add_div, add_comm]
      congr 1 <;> split_ifs <;> simp
    · simp [h1]
  have hcp : ∀ i v, IsProbabilityMeasure (coin (p i v)) := fun i v => coin_prob (p0 i v) (p1 i v)
  have hfair : IsProbabilityMeasure (coin fun _ => 1 / 2) :=
    coin_prob (fun _ => by norm_num) (by norm_num)
  let μA : Measure (ℤ → Bool) := Measure.infinitePi fun _ => coin fun _ => 1 / 2
  let μC : Measure (Coins V) := Measure.infinitePi fun x => coin (p x.1 x.2.2)
  let ν : Measure Conf := (μA.prod μC).map (lift f v₀ b)
  have hm : Measurable (lift f v₀ b) := measurable_lift f v₀ b
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨ν, hν, ?_, ?_⟩
  · -- corrección casi segura
    have h1 : ∀ᵐ c ∂μC, ∀ x : Bool × ℕ × V, 0 < p x.1 x.2.2 (c x) := by
      rw [ae_all_iff]
      intro x
      have hx := (measurePreserving_eval_infinitePi (fun x : Bool × ℕ × V => coin (p x.1 x.2.2)) x)
      have h2 : ∀ᵐ r ∂(coin (p x.1 x.2.2)), 0 < p x.1 x.2.2 r := by
        rw [ae_iff_of_countable]
        intro r hr
        rw [coin_singleton] at hr
        by_contra hc
        exact hr (ENNReal.ofReal_of_nonpos (not_lt.1 hc))
      exact hx.quasiMeasurePreserving.ae h2
    have h2 : ∀ᵐ x ∂(μA.prod μC), Correct f g q 1 (lift f v₀ b x) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae h1] with x hx law t ht
      obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have e : reading law (lift f v₀ b x) = prescribed f v₀ b law x.2 :=
        funext (reading_lift f v₀ b law x)
      rw [e, hv₀, state_prescribed, ← hv₀]
      have pos : ∀ t, 0 < y law (path f v₀ law x.2 t) := by
        intro t; induction t with
        | zero => exact hq law
        | succ t ih =>
          have h3 := hx (law, t, path f v₀ law x.2 t)
          simp only [p, weight, ite_eq_left ih] at h3
          split_ifs at h3 with h4
          · exact (div_pos_iff_of_pos_right (mul_pos (hl law) ih)).1 h3
          · exact absurd h3 (lt_irrefl _)
      have h3 := hx (law, t, path f v₀ law x.2 t)
      simp only [p, weight, ite_eq_left (pos t)] at h3
      split_ifs at h3 with h4
      · exact h4
      · exact absurd h3 (lt_irrefl _)
    exact (ae_map_iff hm.aemeasurable (measurableSet_correct f g q 1)).2 h2
  · -- ningún patrón de ventana es demasiado probable
    set Y : ℝ := ∑ i, ∑ v, y i v with hY
    have hYv : ∀ i v, y i v ≤ Y := fun i v =>
      (single_le_sum (fun v _ => hy i v) (mem_univ v)).trans
        (single_le_sum (f := fun i => ∑ v, y i v) (fun i _ => sum_nonneg fun v _ => hy i v)
          (mem_univ i))
    have Y0 : 0 < Y := (hq false).trans_le (hYv _ _)
    have l0 := hl false
    have l1 := hl true
    have q0 := hq false
    have q1 := hq true
    have chain : ∀ (i : Bool) (c : Coins V) (m : ℕ),
        (∏ t ∈ range m, p i (path f v₀ i c t) (c (i, t, path f v₀ i c t))) ≤
          Y / (y i v₀ * l i ^ m) := by
      intro i c m
      rw [le_div_iff₀ (mul_pos (hq i) (pow_pos (hl i) m))]
      refine le_trans ?_ (hYv i (path f v₀ i c m))
      induction m with
      | zero => simp [path]
      | succ m ih =>
        rw [prod_range_succ]
        set P := ∏ t ∈ range m, p i (path f v₀ i c t) (c (i, t, path f v₀ i c t)) with hP
        set u := path f v₀ i c m with hu
        set r := c (i, m, u) with hr
        have e : path f v₀ i c (m + 1) = f u r := rfl
        rw [e]
        have hs : y i u * (l i * p i u r) ≤ y i (f u r) := by
          by_cases h1 : 0 < y i u
          · simp only [p, weight, ite_eq_left h1]
            split_ifs
            · have := (mul_pos (hl i) h1).ne'
              have h3 := h1.ne'
              have h4 := (hl i).ne'
              rw [show y i u * (l i * (y i (f u r) / (l i * y i u))) = y i (f u r) by field_simp]
            · simpa using hy i (f u r)
          · have : y i u = 0 := le_antisymm (not_lt.1 h1) (hy i u)
            rw [this, zero_mul]; exact hy i _
        calc P * p i u r * (y i v₀ * l i ^ (m + 1))
            = (P * (y i v₀ * l i ^ m)) * (l i * p i u r) := by ring
          _ ≤ y i u * (l i * p i u r) :=
              mul_le_mul_of_nonneg_right ih (mul_nonneg (hl i).le (p0 i u r))
          _ ≤ _ := hs
    have bound : ∀ (L : ℕ) (w : Win L), marg ν L w ≤ (1 / 2) ^ (2 * L + 1) *
        ((Y / (y true v₀ * l true ^ L)) * (Y / (y false v₀ * l false ^ L))) := by
      intro L w
      have e1 : marg ν L w = (μA.prod μC).real (lift f v₀ b ⁻¹' (restr L ⁻¹' {w})) := by
        simp only [marg, ν, Measure.real]
        rw [Measure.map_apply hm (measurable_restr L (measurableSet_singleton w))]
      rw [e1]
      rcases Set.eq_empty_or_nonempty (lift f v₀ b ⁻¹' (restr L ⁻¹' {w})) with h0 | ⟨⟨A, c⟩, hx⟩
      · rw [h0]; simp only [measureReal_empty]; positivity
      let SC : Finset (Bool × ℕ × V) :=
        ((univ : Finset Bool) ×ˢ range L).image fun a => (a.1, a.2, path f v₀ a.1 c a.2)
      let box : Set ((ℤ → Bool) × Coins V) :=
        (Set.pi (Icc (-(L : ℤ)) L : Finset ℤ) fun j => {A j}) ×ˢ (Set.pi SC fun x => {c x})
      have hsub : lift f v₀ b ⁻¹' (restr L ⁻¹' {w}) ⊆ box := by
        rintro ⟨A', c'⟩ hx'
        have hw : restr L (lift f v₀ b (A', c')) = restr L (lift f v₀ b (A, c)) :=
          (show _ = w from hx').trans (show _ = w from hx).symm
        have w1 : ∀ j (hj : j ∈ Icc (-(L : ℤ)) L), (lift f v₀ b (A', c')).1 j =
            (lift f v₀ b (A, c)).1 j := fun j hj => congrFun (congrArg Prod.fst hw) ⟨j, hj⟩
        have w2 : ∀ j (hj : j ∈ Icc (-(L : ℤ)) L), (lift f v₀ b (A', c')).2 j =
            (lift f v₀ b (A, c)).2 j := fun j hj => congrFun (congrArg Prod.snd hw) ⟨j, hj⟩
        have rd : ∀ i t, t ≤ L → prescribed f v₀ b i c' t = prescribed f v₀ b i c t := by
          intro i t ht
          have m1 : (t : ℤ) ∈ Icc (-(L : ℤ)) L := mem_Icc.2 (by omega)
          have m2 : -(t : ℤ) ∈ Icc (-(L : ℤ)) L := mem_Icc.2 (by omega)
          have a1 := reading_lift f v₀ b i (A', c') t
          have a2 := reading_lift f v₀ b i (A, c) t
          rw [← a1, ← a2]
          cases i
          · rw [reading_false, reading_false, w1 _ m2, w2 _ m1]
          · rw [reading_true, reading_true, w1 _ m1, w2 _ m2]
        have pt : ∀ i t, t ≤ L → path f v₀ i c' t = path f v₀ i c t := by
          intro i t; induction t with
          | zero => intro _; rfl
          | succ t ih =>
            intro ht
            show f (path f v₀ i c' t) (prescribed f v₀ b i c' (t + 1)) =
              f (path f v₀ i c t) (prescribed f v₀ b i c (t + 1))
            rw [ih (by omega), rd i _ ht]
        refine ⟨fun j hj => w1 j hj, fun x hx => ?_⟩
        obtain ⟨⟨i, t⟩, hit, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        have ht : t < L := mem_range.1 (mem_product.1 hit).2
        have h2 : c' (i, t, path f v₀ i c' t) = c (i, t, path f v₀ i c t) := rd i (t + 1) ht
        rw [pt i t ht.le] at h2
        exact h2
      refine (measureReal_mono hsub).trans ?_
      have e2 : (μA.prod μC) box = ENNReal.ofReal ((1 / 2) ^ (2 * L + 1) *
          ∏ i, ∏ t ∈ range L, p i (path f v₀ i c t) (c (i, t, path f v₀ i c t))) := by
        have cA : (Icc (-(L : ℤ)) L).card = 2 * L + 1 := by
          rw [Int.card_Icc]; omega
        have pA : μA (Set.pi (Icc (-(L : ℤ)) L : Finset ℤ) fun j => {A j}) =
            ENNReal.ofReal ((1 / 2) ^ (2 * L + 1)) := by
          rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
          simp only [coin_singleton]
          rw [prod_const, cA, ENNReal.ofReal_pow (by norm_num)]
        have pC : μC (Set.pi SC fun x => {c x}) = ENNReal.ofReal
            (∏ i, ∏ t ∈ range L, p i (path f v₀ i c t) (c (i, t, path f v₀ i c t))) := by
          rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
          simp only [coin_singleton]
          rw [prod_image (by
            rintro ⟨i, t⟩ _ ⟨i', t'⟩ _ he
            simp only [Prod.mk.injEq] at he
            exact Prod.ext he.1 he.2.1), ← ENNReal.ofReal_prod_of_nonneg fun _ _ => p0 _ _ _,
            prod_product]
        rw [Measure.prod_prod, pA, pC, ← ENNReal.ofReal_mul (by positivity)]
      have nn : ∀ i, 0 ≤ ∏ t ∈ range L, p i (path f v₀ i c t) (c (i, t, path f v₀ i c t)) :=
        fun i => prod_nonneg fun _ _ => p0 _ _ _
      rw [Measure.real, e2, ENNReal.toReal_ofReal
        (mul_nonneg (by positivity) (prod_nonneg fun i _ => nn i)), Fintype.prod_bool]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (chain _ _ _) (chain _ _ _) (nn _) (by positivity)
    refine ⟨Real.logb 2 (Y / y true v₀ * (Y / y false v₀)), fun L => ?_⟩
    have h1 := entropy_upper (marg ν L) (fun _ => measureReal_nonneg) (marg_sum ν L)
      (M := (Fintype.card (Win L) : ℝ)) (by exact_mod_cast Fintype.card_pos) (bound L)
    refine h1.trans (le_of_eq ?_)
    have e : (1 / 2 : ℝ) ^ (2 * L + 1) *
        ((Y / (y true v₀ * l true ^ L)) * (Y / (y false v₀ * l false ^ L))) *
          (Fintype.card (Win L) : ℝ) =
        2 ^ (2 * L + 1) * (Y / y true v₀ * (Y / y false v₀)) / (l false * l true) ^ L := by
      rw [card_win]; push_cast
      rw [mul_pow, one_div, inv_pow]
      field_simp
    rw [e, Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity)
      (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast; ring

end

/-! ### La máquina de los dos caminos -/

/-- Componentes del vector propio del camino de `k` vértices. -/
noncomputable def sine (k j : ℕ) : ℝ := Real.sin (j * (Real.pi / (2 * k + 1)))

lemma sine_zero (k : ℕ) : sine k 0 = 0 := by simp [sine]

lemma sine_pos {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : 0 < sine k j := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h2 : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have h3 := angle_pos k
  have hπ : (2 * (k : ℝ) + 1) * (Real.pi / (2 * k + 1)) = Real.pi := by field_simp
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc (j : ℝ) * (Real.pi / (2 * k + 1)) < (2 * k + 1) * (Real.pi / (2 * k + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) h3
    _ = Real.pi := hπ

lemma sine_step (k j : ℕ) : sine k (j + 2) + sine k j = h k * sine k (j + 1) := by
  set θ := Real.pi / (2 * (k : ℝ) + 1) with hθ
  have a : ((j + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have b : (j : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  simp only [sine, h, ← hθ]
  rw [a, b, Real.sin_add, Real.sin_sub]; ring

lemma sine_reflect (k : ℕ) : sine k (k + 1) = sine k k := by
  have hπ : (2 * (k : ℝ) + 1) * (Real.pi / (2 * k + 1)) = Real.pi := by field_simp
  simp only [sine]
  rw [← Real.sin_pi_sub]
  congr 1
  nth_rewrite 1 [← hπ]
  push_cast; ring

variable {n : ℕ}

def right (v : Fin n) : Fin n := ⟨if v.1 + 1 < n then v.1 + 1 else v.1, by split_ifs <;> omega⟩
def left (v : Fin n) : Fin n := ⟨v.1 - 1, by omega⟩

/-- Cada símbolo intercambia vecinos alternos y deja fijo el extremo sobrante. -/
def zig (v : Fin n) (r : Bool) : Fin n := if decide (v.1 % 2 = 1) = r then right v else left v

/-- Salida 0 en los arcos del camino izquierdo, de `a` vértices, y 1 en los del derecho. -/
def zigOut (a : ℕ) (v : Fin n) (r : Bool) : Bool :=
  if decide (v.1 % 2 = 1) = r then decide (a ≤ v.1 + 1) else decide (a ≤ v.1)

lemma zig_zig (v : Fin n) (r : Bool) : zig (zig v r) r = v := by
  obtain ⟨v, hv⟩ := v
  apply Fin.ext
  simp only [zig, right, left]
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> cases r <;> simp [h] <;> split_ifs <;>
    simp_all <;> omega

lemma zig_bijective (r : Bool) : Function.Bijective fun v : Fin n => zig v r :=
  Function.Involutive.bijective fun v => zig_zig v r

lemma op_zig (a : ℕ) (i : Bool) (x : Fin n → ℝ) (v : Fin n) :
    op zig (zigOut a) i x v = (if decide (a ≤ v.1 + 1) = i then x (right v) else 0) +
      if decide (a ≤ v.1) = i then x (left v) else 0 := by
  rcases Nat.mod_two_eq_zero_or_one v.1 with h | h <;>
    simp [op, zig, zigOut, h, add_comm]

/-- Vectores propios de los dos caminos, numerados desde el vértice común `a - 1`. -/
noncomputable def zigVec (n a : ℕ) (i : Bool) (v : Fin n) : ℝ :=
  if i then (if a ≤ v.1 + 1 then sine (n + 1 - a) (v.1 + 2 - a) else 0)
  else if v.1 < a then sine a (a - v.1) else 0

lemma zigVec_nonneg {a : ℕ} (i : Bool) (v : Fin n) : 0 ≤ zigVec n a i v := by
  have := v.2
  cases i <;> simp only [zigVec, Bool.false_eq_true, ite_true, ite_false] <;> split_ifs
  · exact (sine_pos (by omega) (by omega)).le
  · exact le_rfl
  · exact (sine_pos (by omega) (by omega)).le
  · exact le_rfl

lemma zigVec_eigen {a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) (i : Bool) (v : Fin n)
    (hv : 0 < zigVec n a i v) : op zig (zigOut a) i (zigVec n a i) v =
      h (if i then n + 1 - a else a) * zigVec n a i v := by
  obtain ⟨v, hvn⟩ := v
  rw [op_zig]
  cases i
  · -- camino izquierdo
    have hva : v < a := by
      by_contra hc; simp [zigVec, hc] at hv
    obtain ⟨j, hj⟩ : ∃ j, a - v = j + 1 := ⟨a - v - 1, by omega⟩
    have h1 : ¬ a ≤ v := by omega
    have R : (if decide (a ≤ v + 1) = false then zigVec n a false (right ⟨v, hvn⟩) else 0) =
        sine a j := by
      by_cases h2 : a ≤ v + 1
      · have : j = 0 := by omega
        simp [h2, this, sine_zero]
      · have h3 : v + 1 < n := by omega
        have h4 : v + 1 < a := by omega
        have h5 : a - (v + 1) = j := by omega
        simp [zigVec, right, h3, h4, h5]
    have Lf : zigVec n a false (left ⟨v, hvn⟩) = sine a (j + 2) := by
      have h4 : v - 1 < a := by omega
      simp only [zigVec, left, Bool.false_eq_true, ite_false]
      refine (ite_eq_left h4).trans ?_
      rcases Nat.eq_zero_or_pos v with h5 | h5
      · rw [show a - (v - 1) = a by omega, show j + 2 = a + 1 by omega, sine_reflect]
      · rw [show a - (v - 1) = j + 2 by omega]
    have M : zigVec n a false ⟨v, hvn⟩ = sine a (j + 1) := by simp [zigVec, hva, hj]
    simp only [R, Lf, M, h1, decide_false, ite_true, Bool.false_eq_true, ite_false]
    rw [add_comm, sine_step]
  · -- camino derecho
    have hva : a ≤ v + 1 := by
      by_contra hc; simp [zigVec, hc] at hv
    obtain ⟨j, hj⟩ : ∃ j, v + 2 - a = j + 1 := ⟨v + 1 - a, by omega⟩
    have Lf : (if decide (a ≤ v) = true then zigVec n a true (left ⟨v, hvn⟩) else 0) =
        sine (n + 1 - a) j := by
      by_cases h2 : a ≤ v
      · have h3 : a ≤ v - 1 + 1 := by omega
        have h4 : v - 1 + 2 - a = j := by omega
        simp [zigVec, left, h2, h3, h4]
      · have : j = 0 := by omega
        simp [h2, this, sine_zero]
    have R : zigVec n a true (right ⟨v, hvn⟩) = sine (n + 1 - a) (j + 2) := by
      by_cases h3 : v + 1 < n
      · have h4 : a ≤ v + 1 + 1 := by omega
        have h5 : v + 1 + 2 - a = j + 2 := by omega
        simp [zigVec, right, h3, h4, h5]
      · have h5 : v + 2 - a = n + 1 - a := by omega
        simp only [zigVec, right, ite_eq_right h3, ite_true, ite_eq_left hva]
        rw [h5, show j + 2 = n + 1 - a + 1 by omega, sine_reflect]
    have M : zigVec n a true ⟨v, hvn⟩ = sine (n + 1 - a) (j + 1) := by simp [zigVec, hva, hj]
    simp only [R, Lf, M, hva, decide_true, ite_true]
    rw [sine_step]

/-- **La cota se alcanza.** Para todo `n ≥ 1` hay una máquina reversible de `n` estados y una
preparación que aciertan desde `t = 1` con densidad exactamente `δ n`. -/
theorem density_attained (hn : 1 ≤ n) :
    ∃ (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool) (q : Fin n) (ν : Measure Conf),
      (∀ r, Function.Bijective fun v => f v r) ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ ω ∂ν, Correct f g q 1 ω) ∧
      Tendsto (fun L : ℕ => D ν L / (2 * L + 1)) atTop (𝓝 (δ n)) := by
  set a := (n + 1) / 2 with ha
  have a1 : 1 ≤ a := by omega
  have an : a ≤ n := by omega
  have hd : n + 1 - a = (n + 2) / 2 := by omega
  let v₀ : Fin n := ⟨a - 1, by omega⟩
  let l : Bool → ℝ := fun i => h (if i then n + 1 - a else a)
  have hl : ∀ i, 0 < l i := fun i =>
    one_pos.trans_le (one_le_h (by cases i <;> simp <;> omega))
  have hq : ∀ i, 0 < zigVec n a i (zig (zig v₀ false) false) := by
    intro i
    rw [zig_zig]
    cases i
    · have h1 : a - 1 < a := by omega
      have h2 : a - (a - 1) = 1 := by omega
      simpa [zigVec, v₀, h1, h2] using sine_pos le_rfl a1
    · have h1 : a ≤ a - 1 + 1 := by omega
      have h2 : a - 1 + 2 - a = 1 := by omega
      simpa [zigVec, v₀, h1, h2] using sine_pos (k := n + 1 - a) le_rfl (by omega)
  obtain ⟨ν, hν, hc, C, hC⟩ := attain zig (zigOut a) (zig v₀ false) false (zigVec n a) l hl
    zigVec_nonneg (fun i v => zigVec_eigen a1 an i v) hq
  refine ⟨zig, zigOut a, zig v₀ false, ν, zig_bijective, hν, hc, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro c hcδ
    filter_upwards [density_lower_bound zig (zigOut a) zig_bijective _ 1 ν hc
      (half_pos (sub_pos.2 hcδ))] with L hL
    linarith
  · intro c hcδ
    set k := Real.logb 2 (l false * l true) with hk
    have hδ : δ n = 1 - k / 2 := by simp [δ, hk, l, hd, ← ha]
    obtain ⟨N, hN⟩ := exists_nat_gt ((C + k / 2) / (c - δ n))
    filter_upwards [eventually_ge_atTop N] with L hL
    have h1 : (N : ℝ) ≤ L := by exact_mod_cast hL
    have h2 := (div_lt_iff₀ (sub_pos.2 hcδ)).1 (hN.trans_le h1)
    have h3 : 0 ≤ (L : ℝ) * (c - δ n) := mul_nonneg (by positivity) (sub_pos.2 hcδ).le
    rw [div_lt_iff₀ (by positivity)]
    have h4 := hC L
    have h5 : (2 * (L : ℝ) + 1) + C - L * k = (2 * L + 1) * δ n + (C + k / 2) := by
      rw [hδ]; ring
    nlinarith [sub_pos.2 hcδ]

/-- **Mínimo exacto de la sección 6.** `δ n` es el menor coste por celda entre todas las máquinas
preparadas y reversibles de `n` estados, todas las preparaciones y todos los plazos fijos. -/
theorem density_isLeast (hn : 1 ≤ n) :
    IsLeast {c : EReal | ∃ (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool) (q : Fin n)
        (T : ℕ) (ν : Measure Conf), (∀ r, Function.Bijective fun v => f v r) ∧
        IsProbabilityMeasure ν ∧ (∀ᵐ ω ∂ν, Correct f g q T ω) ∧
        c = liminf (fun L : ℕ => ((D ν L / (2 * L + 1) : ℝ) : EReal)) atTop}
      ((δ n : ℝ) : EReal) := by
  constructor
  · obtain ⟨f, g, q, ν, hf, hν, hc, ht⟩ := density_attained hn
    exact ⟨f, g, q, 1, ν, hf, hν, hc,
      ((continuous_coe_real_ereal.tendsto _).comp ht).liminf_eq.symm⟩
  · rintro c ⟨f, g, q, T, ν, hf, hν, hc, rfl⟩
    exact density_liminf f g hf q T ν hc

/-- **Mínimo exacto con plazo aleatorio.** Esperar un tiempo variable, aunque no esté acotado, no
abarata la preparación: el mínimo sigue siendo `δ n`. -/
theorem density_isLeast_eventual (hn : 1 ≤ n) :
    IsLeast {c : EReal | ∃ (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool) (q : Fin n)
        (ν : Measure Conf), (∀ r, Function.Bijective fun v => f v r) ∧
        IsProbabilityMeasure ν ∧ (∀ᵐ ω ∂ν, ∃ T, Correct f g q T ω) ∧
        c = liminf (fun L : ℕ => ((D ν L / (2 * L + 1) : ℝ) : EReal)) atTop}
      ((δ n : ℝ) : EReal) := by
  constructor
  · obtain ⟨f, g, q, T, ν, hf, hν, hc, h⟩ := (density_isLeast hn).1
    exact ⟨f, g, q, ν, hf, hν, hc.mono fun _ h => ⟨T, h⟩, h⟩
  · rintro c ⟨f, g, q, ν, hf, hν, hc, rfl⟩
    exact density_liminf_eventual f g hf q ν hc

/-! ### Comportamiento para `n` grande -/

lemma one_sub_cos (x : ℝ) : 1 - Real.cos x = x ^ 2 / 2 * Real.sinc (x / 2) ^ 2 := by
  have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    rw [this, Real.cos_sq']; ring
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [h1, Real.sinc_of_ne_zero (by simpa using hx)]
    field_simp; ring

/-- Si `θ → 0` y `n θ → c`, entonces `n² (-ln cos θ) → c² / 2`. -/
lemma tendsto_log_cos {θ : ℕ → ℝ} {c : ℝ} (h0 : Tendsto θ atTop (𝓝 0))
    (h1 : Tendsto (fun n : ℕ => n * θ n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * -Real.log (Real.cos (θ n))) atTop (𝓝 (c ^ 2 / 2)) := by
  have hcos : Tendsto (fun n => Real.cos (θ n)) atTop (𝓝 1) := by
    have h2 := (Real.continuous_cos.tendsto 0).comp h0
    rw [Real.cos_zero] at h2; exact h2
  have hsinc : Tendsto (fun n => Real.sinc (θ n / 2)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n => θ n / 2) atTop (𝓝 0) := by simpa using h0.div_const 2
    have h3 := (Real.continuous_sinc.tendsto 0).comp h2
    rw [Real.sinc_zero] at h3; exact h3
  have low : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 - Real.cos (θ n))) atTop (𝓝 (c ^ 2 / 2)) := by
    have h2 := ((h1.pow 2).div_const 2).mul (hsinc.pow 2)
    rw [one_pow, mul_one] at h2
    refine h2.congr fun n => ?_
    rw [one_sub_cos]; ring
  have up : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 - Real.cos (θ n)) / Real.cos (θ n)) atTop
      (𝓝 (c ^ 2 / 2)) := by
    have h2 := low.div hcos one_ne_zero
    rw [div_one] at h2; exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
  · filter_upwards [hcos.eventually_const_lt one_pos] with n hn
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hn]) (sq_nonneg _)
  · filter_upwards [hcos.eventually_const_lt one_pos] with n hn
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h2 := Real.one_sub_inv_le_log_of_pos hn
    have h3 : (1 - Real.cos (θ n)) / Real.cos (θ n) = (Real.cos (θ n))⁻¹ - 1 := by field_simp
    linarith

/-- Los dos caminos tienen unos `n / 2` vértices, así que cada uno aporta `π² / 2`. -/
lemma tendsto_path (u : ℕ → ℕ) (h1 : ∀ n, n ≤ 2 * u n + 1) (h2 : ∀ n, 2 * u n + 1 ≤ n + 3) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * -Real.log (Real.cos (Real.pi / (2 * (u n : ℝ) + 1)))) atTop
      (𝓝 (Real.pi ^ 2 / 2)) := by
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) * (Real.pi / (2 * (u n : ℝ) + 1))) atTop
      (𝓝 Real.pi) := by
    have h4 : Tendsto (fun n : ℕ => (n : ℝ) / (2 * (u n : ℝ) + 1)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_natCast_div_add_atTop (3 : ℝ))
        tendsto_const_nhds (fun n => ?_) (fun n => ?_)
      · have : (2 * (u n : ℝ) + 1) ≤ n + 3 := by exact_mod_cast h2 n
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) this
      · have : (n : ℝ) ≤ 2 * (u n : ℝ) + 1 := by exact_mod_cast h1 n
        exact (div_le_one (by positivity)).2 this
    have h5 := h4.const_mul Real.pi
    rw [mul_one] at h5
    exact h5.congr fun n => by ring
  refine tendsto_log_cos ?_ h3
  have h4 := h3.div_atTop tendsto_natCast_atTop_atTop
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma cos_angle_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Real.cos (Real.pi / (2 * (k : ℝ) + 1)) := by
  have := one_le_h hk
  unfold h at this; linarith

/-- `δ n` en términos de los logaritmos de los dos cosenos. -/
lemma δ_eq {n : ℕ} (hn : 1 ≤ n) :
    δ n = (-Real.log (Real.cos (Real.pi / (2 * (((n + 1) / 2 : ℕ) : ℝ) + 1))) +
      -Real.log (Real.cos (Real.pi / (2 * (((n + 2) / 2 : ℕ) : ℝ) + 1)))) / (2 * Real.log 2) := by
  have c1 := cos_angle_pos (show 1 ≤ (n + 1) / 2 by omega)
  have c2 := cos_angle_pos (show 1 ≤ (n + 2) / 2 by omega)
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [δ, h, Real.logb]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) c1.ne',
    Real.log_mul (by norm_num) c2.ne']
  field_simp; ring

/-- Ninguna memoria finita alcanza coste cero. -/
theorem δ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < δ n := by
  have key : ∀ k : ℕ, 1 ≤ k → 0 < -Real.log (Real.cos (Real.pi / (2 * (k : ℝ) + 1))) := by
    intro k hk
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith [angle_le hk, Real.pi_pos]) (angle_pos k)
    rw [Real.cos_zero] at h1
    linarith [Real.log_neg (cos_angle_pos hk) h1]
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [δ_eq hn]
  exact div_pos (add_pos (key _ (by omega)) (key _ (by omega))) (by positivity)

/-- **Ley para `n` grande.** `n² δ n` tiende a `π² / (2 ln 2)`. -/
theorem δ_asymptotic :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * δ n) atTop (𝓝 (Real.pi ^ 2 / (2 * Real.log 2))) := by
  have h1 := ((tendsto_path (fun n => (n + 1) / 2) (fun n => by omega) fun n => by omega).add
    (tendsto_path (fun n => (n + 2) / 2) (fun n => by omega) fun n => by omega)).div_const
      (2 * Real.log 2)
  rw [add_halves] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [δ_eq hn]; ring

/-- **Duplicar los estados divide el coste por cuatro** en el límite de `n` grande. -/
theorem δ_doubling : Tendsto (fun n : ℕ => δ n / δ (2 * n)) atTop (𝓝 4) := by
  have c0 : Real.pi ^ 2 / (2 * Real.log 2) ≠ 0 := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have := Real.pi_pos
    positivity
  have h1 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have h2 := (δ_asymptotic.div (δ_asymptotic.comp h1) c0).const_mul 4
  rw [div_self c0, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h3 := (δ_pos (show 1 ≤ 2 * n by omega)).ne'
  simp only [Function.comp, Pi.div_apply]
  push_cast
  field_simp; ring

/-- El coste mínimo tiende a cero al crecer la memoria. -/
theorem δ_tendsto_zero : Tendsto δ atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  refine (δ_asymptotic.div_atTop h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ### Umbral de cuatro estados, con actualización libre -/

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Estados desde los que alguna palabra de `k` lecturas produce una estimación distinta de `i`. -/
def risk (f : V → Bool → V) (g : V → Bool → Bool) (i : Bool) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => univ.filter fun v => ∃ r, g v r ≠ i ∨ f v r ∈ risk f g i k

variable {f : V → Bool → V} {g : V → Bool → Bool} {i : Bool}

lemma mem_risk {k : ℕ} {v : V} :
    v ∈ risk f g i (k + 1) ↔ ∃ r, g v r ≠ i ∨ f v r ∈ risk f g i k := by simp [risk]

lemma risk_mono : Monotone (risk f g i) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => simp [risk]
  | succ k ih =>
    intro v hv
    obtain ⟨r, hr⟩ := mem_risk.1 hv
    exact mem_risk.2 ⟨r, hr.imp_right fun h => ih h⟩

/-- Si un error es posible, lo es en a lo sumo tantos pasos como estados. -/
lemma risk_le {N k : ℕ} (hN : Fintype.card V ≤ N) : risk f g i k ⊆ risk f g i N := by
  have grow : ∀ m, m ≤ (risk f g i m).card ∨ ∃ j < m, risk f g i (j + 1) = risk f g i j := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rcases ih with h | ⟨j, hj, h⟩
      · by_cases he : risk f g i (m + 1) = risk f g i m
        · exact .inr ⟨m, by omega, he⟩
        · have : (risk f g i m).card < (risk f g i (m + 1)).card := card_lt_card ((risk_mono (Nat.le_succ m)).lt_of_ne (Ne.symm he))
          exact .inl (by omega)
      · exact .inr ⟨j, by omega, h⟩
  rcases grow (N + 1) with h | ⟨j, hj, h⟩
  · have := card_le_univ (risk f g i (N + 1)); omega
  · refine Subset.trans ?_ (risk_mono (show j ≤ N by omega))
    induction k with
    | zero => simp [risk]
    | succ k ih =>
      intro v hv
      obtain ⟨r, hr⟩ := mem_risk.1 hv
      rw [← h]
      exact mem_risk.2 ⟨r, hr.imp_right fun h => ih h⟩

/-- Un bloque de `k` lecturas multiplica las palabras correctas por `2 ^ k` a lo sumo, y por
`2 ^ k - 1` si en él cabe un error. -/
lemma words_block {P : V → Prop} (hP : ∀ v r, P v → P (f v r)) {m : ℕ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ v, P v → ((words f g i m v).card : ℝ) ≤ M) (k : ℕ) : ∀ v, P v →
      ((words f g i (m + k) v).card : ℝ) ≤ 2 ^ k * M ∧
      (v ∈ risk f g i k → ((words f g i (m + k) v).card : ℝ) ≤ (2 ^ k - 1) * M) := by
  induction k with
  | zero => intro v hv; exact ⟨by simpa using hM v hv, by simp [risk]⟩
  | succ k ih =>
    intro v hv
    have h1 : ((words f g i (m + (k + 1)) v).card : ℝ) ≤ _ := card_words_succ (f := f) (g := g) i (m + k) v
    have p1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 : ∀ r, (if g v r = i then ((words f g i (m + k) (f v r)).card : ℝ) else 0) ≤ 2 ^ k * M := by
      intro r; split_ifs
      · exact (ih _ (hP v r hv)).1
      · positivity
    have h3 : (2 : ℝ) ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
    simp only [op, Fintype.sum_bool] at h1
    refine ⟨by linarith [h2 true, h2 false], fun hr => ?_⟩
    obtain ⟨r, hr⟩ := mem_risk.1 hr
    have h4 : (if g v r = i then ((words f g i (m + k) (f v r)).card : ℝ) else 0) ≤
        (2 ^ k - 1) * M := by
      split_ifs with h
      · exact (ih _ (hP v r hv)).2 (hr.resolve_left (not_not.2 h))
      · exact mul_nonneg (by linarith) hM0
    cases r
    · linarith [h2 true]
    · linarith [h2 false]

lemma card_words_le (m : ℕ) (v : V) : ((words f g i m v).card : ℝ) ≤ 2 ^ m := by
  have := (words_block (f := f) (g := g) (i := i) (P := fun _ => True) (fun _ _ _ => trivial)
    (m := 0) (M := 1) zero_le_one (by simp [words]) m v trivial).1
  simpa using this

/-- Si cabe un error cada tres lecturas, las palabras correctas crecen a lo sumo como `7 ^ (m/3)`. -/
lemma words_seven {P : V → Prop} (hP : ∀ v r, P v → P (f v r)) (h3 : ∀ v, P v → v ∈ risk f g i 3)
    {μ : ℝ} (μ1 : 1 ≤ μ) (μ3 : μ ^ 3 = 7) (m : ℕ) :
    ∀ v, P v → ((words f g i m v).card : ℝ) ≤ 4 * μ ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv
    rcases lt_or_ge m 3 with hm | hm
    · refine (card_words_le m v).trans ?_
      have h1 : (1 : ℝ) ≤ μ ^ m := one_le_pow₀ μ1
      have h2 : (2 : ℝ) ^ m ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have h1 := (words_block hP (M := 4 * μ ^ m) (by positivity) (ih m (by omega)) 3 v hv).2
        (h3 v hv)
      rw [pow_add, μ3]; linarith

omit [Fintype V] [DecidableEq V] in
lemma state_induction {P : V → Prop} {q : V} (h0 : P q) (hP : ∀ v r, P v → P (f v r))
    (r : ℕ → Bool) (t : ℕ) : P (state f q r t) := by
  induction t with
  | zero => exact h0
  | succ t ih => exact hP _ _ ih

/-- Con tres estados o menos hay una ley para la que, desde cualquier estado alcanzable, cabe un
error en tres lecturas. -/
lemma exists_risk (hV : Fintype.card V ≤ 3) {q : V} {T : ℕ} {ω : Conf} (hω : Correct f g q T ω) :
    ∃ i, ∀ r t, state f q r t ∈ risk f g i 3 := by
  by_contra hc
  push Not at hc
  obtain ⟨r₀, t₀, ha⟩ := hc false
  obtain ⟨r₁, t₁, hb⟩ := hc true
  set a := state f q r₀ t₀ with ha'
  set b := state f q r₁ t₁ with hb'
  let Safe : Bool → V → Prop := fun i v => ∀ k, v ∉ risk f g i k
  have sa : Safe false a := fun k hk => ha (risk_le hV hk)
  have sb : Safe true b := fun k hk => hb (risk_le hV hk)
  have step : ∀ i v r, Safe i v → Safe i (f v r) := fun i v r h k hk =>
    h (k + 1) (mem_risk.2 ⟨r, .inr hk⟩)
  have out : ∀ i v r, Safe i v → g v r = i := fun i v r h => by
    by_contra hg
    exact h 1 (mem_risk.2 ⟨r, .inl hg⟩)
  have disj : ∀ v, Safe false v → ¬ Safe true v := fun v h h' => by
    have := (out _ v true h).symm.trans (out _ v true h'); simp at this
  -- tras el bit común ninguna ley puede estar ya a salvo
  set c := reading false ω 0 with hc'
  have hread : ∀ law, reading law ω 0 = c := by
    intro law; cases law
    · rfl
    · rw [hc', reading_false, reading_true]; simp
  have nv : ∀ i, ¬ Safe i (f q c) := by
    intro i h
    have h1 : ∀ t, Safe i (state f q (reading (!i) ω) (t + 1)) := by
      intro t; induction t with
      | zero =>
        show Safe i (f q (reading (!i) ω 0))
        rw [hread]; exact h
      | succ t ih => exact step _ _ _ ih
    have h2 := (out _ _ (reading (!i) ω (T + 1)) (h1 T)).symm.trans (hω (!i) (T + 1) (by omega))
    cases i <;> simp at h2
  have nq : ∀ i, ¬ Safe i q := fun i h => nv i (step _ _ _ h)
  have hab : a ≠ b := fun h => disj a sa (h ▸ sb)
  have hqa : q ≠ a := fun h => nq false (h ▸ sa)
  have hqb : q ≠ b := fun h => nq true (h ▸ sb)
  have all : ∀ x, x = q ∨ x = a ∨ x = b := by
    intro x
    have h3 : ({q, a, b} : Finset V).card = 3 := card_eq_three.2 ⟨q, a, b, hqa, hqb, hab, rfl⟩
    have h4 : ({q, a, b} : Finset V) = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) (h3 ▸ hV))
    have := mem_univ x
    rw [← h4] at this
    simpa using this
  have hqc : f q c = q := by
    rcases all (f q c) with h | h | h
    · exact h
    · exact absurd (h ▸ sa) (nv false)
    · exact absurd (h ▸ sb) (nv true)
  -- el otro símbolo solo lleva hacia una de las dos zonas
  have only : ∀ i, (f q (!c) = q ∨ Safe i (f q (!c))) → ∀ r t,
      state f q r t = q ∨ Safe i (state f q r t) := by
    intro i hi r t
    refine state_induction (P := fun v => v = q ∨ Safe i v) (.inl rfl) ?_ r t
    rintro v r (rfl | h)
    · rcases Bool.eq_or_eq_not r c with rfl | rfl
      · exact .inl hqc
      · exact hi
    · exact .inr (step _ _ _ h)
  rcases all (f q (!c)) with h | h | h
  · rcases only false (.inl h) r₁ t₁ with h | h
    · exact hqb h.symm
    · exact disj b h sb
  · rcases only false (.inr (h ▸ sa)) r₁ t₁ with h | h
    · exact hqb h.symm
    · exact disj b h sb
  · rcases only true (.inr (h ▸ sb)) r₀ t₀ with h | h
    · exact hqa h.symm
    · exact disj a sa h

omit [DecidableEq V] in
/-- Recuento de ventanas con tres estados o menos. -/
theorem count_three (hV : Fintype.card V ≤ 3) (q : V) (T : ℕ) (hT : ∃ ω, Correct f g q T ω)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop,
      (1 / 2 - Real.logb 2 7 / 6 - ε) * (2 * L + 1) ≤
        Real.logb 2 (Fintype.card (Win L) / (good f g q T L).card) := by
  classical
  obtain ⟨ω, hω⟩ := hT
  set μ : ℝ := (7 : ℝ) ^ (1 / 3 : ℝ) with hμ
  have μ1 : 1 ≤ μ := Real.one_le_rpow (by norm_num) (by norm_num)
  have μ3 : μ ^ 3 = 7 := by
    rw [hμ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have μ2 : Real.logb 2 (2 * μ) = 1 + Real.logb 2 7 / 3 := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num), hμ,
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]
    ring
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have N0 : 0 < N := by
    have : Nonempty V := ⟨q⟩
    rw [hN]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have two : ∀ i m v, ((words f g i m v).card : ℝ) ≤ 4 * 2 ^ m := fun i m v =>
    (card_words_le m v).trans (by linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m])
  have seven : ∀ i, (∀ r t, state f q r t ∈ risk f g i 3) → ∀ m v, (∃ r, state f q r T = v) →
      ((words f g i m v).card : ℝ) ≤ 4 * μ ^ m := by
    rintro i hi m v ⟨r, rfl⟩
    refine words_seven (P := fun v => ∀ r t, state f v r t ∈ risk f g i 3) ?_
      (fun v h => h (fun _ => false) 0) μ1 μ3 m _ ?_
    · intro v b h r t
      have h1 := h (fun s => if s = 0 then b else r (s - 1)) (1 + t)
      rw [state_add] at h1
      simpa [state] using h1
    · intro r' t
      have h1 := hi (fun s => if s < T then r s else r' (s - T)) (T + t)
      rw [state_add] at h1
      have e : ∀ u ≤ T, state f q (fun s => if s < T then r s else r' (s - T)) u = state f q r u := by
        intro u; induction u with
        | zero => intro _; rfl
        | succ u ih =>
          intro hu
          show f (state f q _ u) _ = f (state f q r u) (r u)
          rw [ih (by omega)]; simp [show u < T by omega]
      rw [e T le_rfl] at h1
      simpa using h1
  have hcard : ∀ L, T ≤ L → ((good f g q T L).card : ℝ) ≤
      2 ^ (2 * L + 1) * ((2 ^ T * 2 ^ T * (N * 4) * (N * 4)) * (2 * μ) ^ (L + 1)) := by
    intro L hL
    have grow : (2 * μ) ^ (L + 1 - T) ≤ (2 * μ) ^ (L + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have fin : 2 ^ T * 2 ^ T * (N * 4) * (N * 4) * (2 * μ) ^ (L + 1 - T) ≤
        2 ^ T * 2 ^ T * (N * 4) * (N * 4) * (2 * μ) ^ (L + 1) :=
      mul_le_mul_of_nonneg_left grow (by positivity)
    obtain ⟨i, hi⟩ := exists_risk hV hω
    cases i
    · refine (good_card q T (by norm_num) μ1 (seven false hi) (fun m v _ => two true m v) L).trans
        (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) fin) (by positivity))
      rw [mul_pow]; ring
    · refine (good_card q T (by norm_num) (by norm_num) (fun m v _ => two false m v)
        (seven true hi) L).trans
        (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) fin) (by positivity))
      rw [mul_pow]; ring
  have Gpos : ∀ L, (0 : ℝ) < (good f g q T L).card := fun L => by
    exact_mod_cast card_pos.2 ⟨_, restr_mem_good hω L⟩
  filter_upwards [log_count (by positivity) (by linarith) Gpos hcard hε] with L hL
  rw [μ2] at hL
  refine le_trans (le_of_eq ?_) hL
  ring

end

lemma three_pos : 0 < 1 / 2 - Real.logb 2 7 / 6 := by
  have h1 : Real.logb 2 7 < 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  linarith

/-- **Tres estados no bastan.** Con a lo sumo tres estados preparados, aunque la actualización sea
libre y el plazo aleatorio, toda preparación correcta cuesta al menos `1/2 - log₂ 7 / 6 > 0` bits
por celda. La constante no es la óptima. -/
theorem three_states {n : ℕ} (hn : n ≤ 3) (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool)
    (q : Fin n) (ν : Measure Conf) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ ω ∂ν, ∃ T, Correct f g q T ω) :
    ((1 / 2 - Real.logb 2 7 / 6 : ℝ) : EReal) ≤
      liminf (fun L : ℕ => ((D ν L / (2 * L + 1) : ℝ) : EReal)) atTop :=
  liminf_of_eventually ν fun _ h => density_of_count f g q
    (fun T hT _ h => count_three (by simpa using hn) q T hT h) ν hν h

/-- **Cuatro estados bastan.** Hay una máquina y una preparación correctas desde `t = 1` cuya
divergencia total está acotada en todas las ventanas. -/
theorem four_states {n : ℕ} (hn : 4 ≤ n) :
    ∃ (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool) (q : Fin n) (ν : Measure Conf),
      IsProbabilityMeasure ν ∧ (∀ᵐ ω ∂ν, Correct f g q 1 ω) ∧ ∃ C : ℝ, ∀ L, D ν L ≤ C := by
  let s : ℕ → Fin n := fun k => if h : k < n then ⟨k, h⟩ else ⟨0, by omega⟩
  have hs : ∀ k < 4, (s k).1 = k := fun k hk => by simp [s, show k < n by omega]
  let f : Fin n → Bool → Fin n := fun v r =>
    if v.1 = 0 then s 1 else if v.1 = 1 then (if r then s 3 else s 2) else v
  let g : Fin n → Bool → Bool := fun v r => if v.1 = 1 then r else decide (v.1 = 3)
  let y : Bool → Fin n → ℝ := fun i v =>
    if v.1 = 1 then 1 else if v.1 = (if i then 3 else 2) then 2 else 0
  obtain ⟨ν, hν, hc, C, hC⟩ := attain f g (s 0) false y (fun _ => 2) (fun _ => by norm_num)
    (fun i v => by simp only [y]; split_ifs <;> norm_num)
    (fun i v hv => by
      by_cases h1 : v.1 = 1
      · cases i <;> simp [op, f, g, y, h1, hs]
      · have h2 : v.1 = (if i then 3 else 2) := by
          by_contra h2; simp [y, h1, h2] at hv
        cases i <;> simp at h2 <;> simp [op, f, g, y, h2])
    (fun i => by simp [y, f, hs])
  refine ⟨f, g, s 0, ν, hν, hc, C + 1, fun L => (hC L).trans (le_of_eq ?_)⟩
  have : Real.logb 2 (2 * 2) = 2 := by
    rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [this]; ring

/-- Divergencia acotada implica densidad cero. -/
lemma density_zero {V : Type*} (f : V → Bool → V) (g : V → Bool → Bool) (q : V) (ν : Measure Conf)
    [IsProbabilityMeasure ν] (hν : ∀ᵐ ω ∂ν, ∃ T, Correct f g q T ω) {C : ℝ}
    (hC : ∀ L, D ν L ≤ C) : Tendsto (fun L : ℕ => D ν L / (2 * L + 1)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h1 : ∀ T, (∃ ω, Correct f g q T ω) → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
        ((0 : ℝ) - ε) * (2 * L + 1) ≤
          Real.logb 2 (Fintype.card (Win L) / (good f g q T L).card) := by
      rintro T ⟨ω, hω⟩ ε hε
      refine Eventually.of_forall fun L => ?_
      have h2 : (0 : ℝ) < (good f g q T L).card := by
        exact_mod_cast card_pos.2 ⟨_, restr_mem_good hω L⟩
      have h3 : ((good f g q T L).card : ℝ) ≤ Fintype.card (Win L) := by
        exact_mod_cast card_le_univ _
      have h4 := Real.logb_nonneg (b := 2) (by norm_num) ((one_le_div h2).2 h3)
      have h5 : 0 ≤ ε * (2 * L + 1) := by positivity
      linarith
    filter_upwards [density_of_count f g q h1 ν hν (half_pos (neg_pos.2 hc))] with L hL
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (C / c)
    filter_upwards [eventually_ge_atTop N] with L hL
    have h1 : (N : ℝ) ≤ L := by exact_mod_cast hL
    have h2 := (div_lt_iff₀ hc).1 (hN.trans_le h1)
    have h3 : 0 ≤ (L : ℝ) * c := by positivity
    rw [div_lt_iff₀ (by positivity)]
    linarith [hC L, show c * (2 * (L : ℝ) + 1) = L * c + L * c + c by ring]

/-- **Umbral de cuatro estados.** Una máquina preparada de `n` estados, con actualización libre y
plazo aleatorio, puede acertar con densidad de divergencia cero si y solo si `n ≥ 4`. -/
theorem threshold (n : ℕ) :
    (∃ (f : Fin n → Bool → Fin n) (g : Fin n → Bool → Bool) (q : Fin n) (ν : Measure Conf),
      IsProbabilityMeasure ν ∧ (∀ᵐ ω ∂ν, ∃ T, Correct f g q T ω) ∧
      liminf (fun L : ℕ => ((D ν L / (2 * L + 1) : ℝ) : EReal)) atTop = 0) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨f, g, q, ν, hν, hc, h0⟩
    by_contra hn
    have h1 := three_states (by omega) f g q ν hc
    rw [h0] at h1
    exact absurd (by exact_mod_cast h1) (not_le.2 three_pos)
  · intro hn
    obtain ⟨f, g, q, ν, hν, hc, C, hC⟩ := four_states hn
    have hc' : ∀ᵐ ω ∂ν, ∃ T, Correct f g q T ω := hc.mono fun _ h => ⟨1, h⟩
    refine ⟨f, g, q, ν, hν, hc', ?_⟩
    have := (continuous_coe_real_ereal.tendsto _).comp (density_zero f g q ν hc' hC)
    exact this.liminf_eq

end E10

#print axioms E10.spectral
#print axioms E10.density_lower_bound
#print axioms E10.density_liminf
#print axioms E10.density_attained
#print axioms E10.density_isLeast
#print axioms E10.density_lower_bound_eventual
#print axioms E10.density_isLeast_eventual
#print axioms E10.δ_asymptotic
#print axioms E10.δ_doubling
#print axioms E10.δ_tendsto_zero
#print axioms E10.δ_pos
#print axioms E10.three_states
#print axioms E10.four_states
#print axioms E10.threshold
