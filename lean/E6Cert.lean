/-
E6 · Certificar la identificación sin cambiar la máquina
Lean 4.37.1. Desde lean/, con E5 y E6 compilados: lake env lean E6Cert.lean

Una señal es una función fija del mismo par (memoria, sensor) que ve E6.
Puede ser un pulso. Se exige que aparezca alguna vez desde cada inicio
permitido y que cada emisión garantice acierto actual y futuro, incluso si
el pulso se apaga. El mundo y la posición inicial son siempre desconocidos.

Sin restricción inicial de memoria, ninguna máquina estacionaria de estos
mundos puede emitir una señal segura y garantizada. Para la tabla five de
E6, los únicos arranques admisibles son 1 y 2, por separado o juntos.
El único pulso válido es "memoria = 4". Su primer instante es 5 − x₀,
con la posición numerada de 0 a 3. La máquina no recibe ni x₀ ni el tiempo.
Se mantiene la exploración de E6. No se cuenta el coste del lector de señal.
Es una garantía operacional demostrada desde fuera, no una prueba formal
construida por el observador ni una certificación de la preparación.
-/
import E6

namespace E6.Cert
open E5 E5.Four E6.Four

variable {S : Type} (D : Machine Positions S Bool Bool) (flag : S × Bool → Bool)

def Safe (s : S) : Prop :=
  ∀ (i : Bool) (x : P) (t : Nat),
    flag (view (worlds i) (run (advance (worlds i) D) (x,s) t)) = true →
    ∀ n, Correct worlds D i (run (advance (worlds i) D) (x,s) (t+n))

def Live (s : S) : Prop :=
  ∀ (i : Bool) (x : P), ∃ t,
    flag (view (worlds i) (run (advance (worlds i) D) (x,s) t)) = true

/-- El mismo par local puede aparecer en ambos mundos en el instante cero. -/
theorem arbitrary_start (safe : ∀ s, Safe D flag s) (p : S × Bool) :
    flag p = false := by
  obtain ⟨s,b⟩ := p
  let x : P := if b then 2 else 0
  have eq (i : Bool) : view (worlds i) (x,s) = (s,b) := by
    cases i <;> cases b <;> rfl
  cases h : flag (s,b) with
  | false => rfl
  | true =>
    have label (i : Bool) : (D.read (s,b)).1 = i := by
      have hh := safe s i x 0 (by rw [run, eq]; exact h) 0
      change D.read (view (worlds i) (x,s)) = _ at hh
      rw [eq] at hh
      exact congrArg Sigma.fst hh
    exact Bool.false_ne_true ((label false).symm.trans (label true)) |>.elim

abbrev Signal := Mem × Bool → Bool
def pulse : Signal := fun p => p.1 == 4
def ready (s : Mem) := s = 1 ∨ s = 2
def localPair (i : Bool) (x : P) (s : Mem) (t : Nat) :=
  view (worlds i) (orbit i x s t)

private def right (i : Bool) (x : P) (s : Mem) (t : Nat) : Prop :=
  (five.read (localPair i x s t)).1 = i ∧
  (five.read (localPair i x s t)).2 = (orbit i x s t).1

private instance (i : Bool) (x : P) (s : Mem) (t : Nat) :
    Decidable (right i x s t) := by unfold right; infer_instance

private instance (s : Mem) : Decidable (ready s) := by unfold ready; infer_instance

/-- Primer pulso exacto en los dieciséis arranques preparados. -/
theorem first (i : Bool) (x : P) (s : Mem) (h : ready s) :
    pulse (localPair i x s (5-x.val)) = true ∧
    ∀ t, t < 5-x.val → pulse (localPair i x s t) = false := by
  have test : ∀ j a b, ready b →
      pulse (localPair j a b (5-a.val)) = true ∧
      ∀ t : Fin 5, t.val < 5-a.val → pulse (localPair j a b t.val) = false := by
    decide +kernel
  exact ⟨(test i x s h).1,fun t ht => (test i x s h).2 ⟨t,by omega⟩ ht⟩

theorem pulse_safe (s : Mem) (h : ready s) : Safe five pulse s := by
  have test : ∀ i x b, ready b → ∀ t : Fin 7, pulse (localPair i x b t.val) = true →
      ∀ k : Fin 7, t.val ≤ k.val → right i x b k.val := by
    decide +kernel
  intro i x t on n
  by_cases late : 7 ≤ t+n
  · rw [show t+n = 7+(t+n-7) by omega]
    exact from_seven i (x,s) _
  · have hh := test i x s h ⟨t,by omega⟩ on ⟨t+n,by omega⟩ (Nat.le_add_right t n)
    exact Sigma.ext hh.1 (heq_of_eq hh.2)

/-- Reducción exacta a prefijo y un periodo, para cualquier tiempo. -/
private theorem window (i : Bool) (x : P) (s : Mem) (t : Nat) :
    ∃ k : Fin 13, localPair i x s t = localPair i x s k.val := by
  by_cases small : t < 13
  · exact ⟨⟨t,small⟩,rfl⟩
  have range : 0 < limit i ∧ limit i ≤ 6 := by cases i <;> decide
  let n := t - (7 + limit i)
  have he : orbit i x s t = orbit i x s (7+n) := by
    unfold orbit
    rw [show t = 7 + limit i + n by unfold n; omega, run_add _ _ (7+limit i),
        run_add _ _ 7 n]
    exact congrArg (fun v => run (advance (worlds i) five) v n) (periods i x s).1
  have decr : 7+n < t := by unfold n; omega
  obtain ⟨k,hk⟩ := window i x s (7+n)
  exact ⟨k,(congrArg (view (worlds i)) he).trans hk⟩
termination_by t
decreasing_by exact decr

/-- Un solo contraejemplo en cualquier fecha prohíbe señalizar ese par. -/
private def unsafePair (s : Mem) (p : Mem × Bool) : Prop :=
  ∃ i x, ∃ t : Fin 7, localPair i x s t.val = p ∧ ¬right i x s t.val

private instance (s : Mem) (p : Mem × Bool) : Decidable (unsafePair s p) := by
  unfold unsafePair; infer_instance

variable {f : Signal} {s : Mem}

private theorem exclude (safe : Safe five f s) (p : Mem × Bool)
    (bad : unsafePair s p) : f p ≠ true := by
  obtain ⟨i,x,t,rfl,wrong⟩ := bad
  intro on
  have hh := safe i x t.val on 0
  exact wrong ⟨congrArg Sigma.fst hh,congrArg (fun a : Sigma Positions => a.2) hh⟩

theorem necessary (safe : Safe five f s) (live : Live five f s) : ready s := by
  have test : ∀ b, ¬ready b → ∀ k : Fin 13,
      unsafePair b (localPair false 0 b k.val) := by decide +kernel
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,on⟩ := live false 0
  obtain ⟨k,hk⟩ := window false 0 s t
  change f (localPair false 0 s t) = true at on
  rw [hk] at on
  exact exclude safe _ (test s bad k) on

private theorem only_four (h : ready s) (safe : Safe five f s)
    (p : Mem × Bool) (on : f p = true) : p.1 = 4 := by
  have test : ∀ b, ready b → ∀ a y, a ≠ (4 : Mem) → unsafePair b (a,y) := by
    decide +kernel
  exact Classical.byContradiction fun ne => exclude safe p (test s h p.1 p.2 ne) on

theorem unique (safe : Safe five f s) (live : Live five f s) : f = pulse := by
  have h := necessary safe live
  have test : ∀ b, ready b → ∀ i, ∀ k : Fin 13,
      (localPair i 0 b k.val).1 = 4 → localPair i 0 b k.val = (4,!i) := by
    decide +kernel
  have fires (i : Bool) : f (4,!i) = true := by
    obtain ⟨t,on⟩ := live i 0
    obtain ⟨k,hk⟩ := window i 0 s t
    change f (localPair i 0 s t) = true at on
    rw [hk] at on
    rw [test s h i k (only_four h safe _ on)] at on
    exact on
  funext p
  by_cases e : p.1 = 4
  · obtain ⟨a,y⟩ := p
    change a = 4 at e
    subst a
    cases y
    · exact fires true
    · exact fires false
  · have off : f p ≠ true := fun on => e (only_four h safe p on)
    simp [pulse,e,off]

theorem characterization (b : Mem) (g : Signal) :
    Safe five g b ∧ Live five g b ↔ ready b ∧ g = pulse := by
  constructor
  · rintro ⟨hs,hl⟩
    exact ⟨necessary hs hl,unique hs hl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨pulse_safe b h,fun i x => ⟨_,(first i x b h).1⟩⟩

/-- Una señal válida se apaga al paso siguiente. La corrección sí persiste. -/
theorem one_step (safe : Safe five f s) (live : Live five f s)
    (i : Bool) (x : P) (t : Nat) (on : f (localPair i x s t) = true) :
    f (localPair i x s (t+1)) = false := by
  have move : ∀ j (a : P) (b : Mem), pulse (view (worlds j) (a,b)) = true →
      pulse (view (worlds j) (advance (worlds j) five (a,b))) = false := by
    decide +kernel
  rw [unique safe live] at on ⊢
  exact move i (orbit i x s t).1 (orbit i x s t).2 on

end E6.Cert

#print axioms E6.Cert.arbitrary_start
#print axioms E6.Cert.first
#print axioms E6.Cert.characterization
#print axioms E6.Cert.one_step

