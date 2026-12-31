/-
E5 · Memoria auxiliar para sincronizar y explorar
Lean 4.37.1 · Sólo Std · Comprobación local: lean E5.lean
Modelo y datos de E4: nacho09021973/informational-autonomy, 061beaf.
Este archivo es independiente de Q6. Los resultados no presuponen Langlands.

Un controlador determinista sólo recibe su memoria (q,b) y el sensor actual.
La acción queda determinada por esos datos y puede incorporarse en la actualización.
Sincronizar significa alcanzar q = p(x) y conservar esa relación. Explorar
significa volver a cada posición después de cualquier instante. La hipótesis
Apart exige que, a igualdad de sensor, las posiciones de mundos distintos
tengan códigos q distintos. En C4/K4 se deduce de las leyes de E4 y de la
inyectividad de la codificación, una vez normalizada la de C4 a la identidad.

memory_bound: si todo recorrido periódico que cubre X y tiene periodo menor
que L admite una trayectoria con idénticas lecturas en Z, se necesita
L ≤ |X| · |B|. Se cuentan estados auxiliares, no bits. La cota es necesaria.
no_aux: obstrucción para dos movimientos inversos y al menos tres posiciones.
Four.short_copied y Four.six_separates: el umbral exacto es L = 6.
Four.one_bit_optimal: dos estados auxiliares necesarios y suficientes.
Se elige una política fija. No se afirma que la política surja por aprendizaje,
que la evolución sea reversible ni que seis sea el periodo del controlador.
El recorrido de seis pasos sirve para calcular la cota inferior.

Idea de la prueba. En una trayectoria alineada, la pareja posición y memoria
auxiliar determina el estado entero. Una repetición de la pareja produce un
ciclo que cubre el mundo. Si el mismo ciclo de acciones y lecturas pudiera
reproducirse en el otro mundo, con la misma memoria inicial, el controlador
actualizaría ambas memorias de igual manera y nunca se alinearía allí.
Por tanto el periodo está entre L y el número de parejas disponibles.
-/
import Std

namespace E5

structure World (X O U : Type) where
  obs : X → O
  move : X → U → X

structure Agent (Q B O U : Type) where
  act : (Q × B) → O → U
  update : (Q × B) → O → Q × B

variable {X Z O U Q B : Type}

def step (W : World X O U) (D : Agent Q B O U) (s : X × Q × B) : X × Q × B :=
  (W.move s.1 (D.act s.2 (W.obs s.1)), D.update s.2 (W.obs s.1))

def run {S : Type} (f : S → S) (s : S) : Nat → S
  | 0 => s
  | n+1 => f (run f s n)

theorem run_add {S : Type} (f : S → S) (s : S) (i j : Nat) :
    run f s (i+j) = run f (run f s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, run, ih]; rfl

def Inv (W : World X O U) (D : Agent Q B O U) (p : X → Q) : Prop :=
  ∀ (s : X × Q × B), s.2.1 = p s.1 → (step W D s).2.1 = p (step W D s).1

def Hits (W : World X O U) (D : Agent Q B O U) (p : X → Q) : Prop :=
  ∀ s, ∃ t, (run (step W D) s t).2.1 = p (run (step W D) s t).1

def Covers (W : World X O U) (D : Agent Q B O U) : Prop :=
  ∀ s x t, ∃ n, (run (step W D) s (t+n)).1 = x

def Apart (W : World X O U) (V : World Z O U) (p : X → Q) (r : Z → Q) : Prop :=
  ∀ x z, W.obs x = V.obs z → p x ≠ r z

theorem stays {W : World X O U} {D : Agent Q B O U} {p : X → Q}
    (hi : Inv W D p) (s : X × Q × B) (hs : s.2.1 = p s.1) (t : Nat) :
    (run (step W D) s t).2.1 = p (run (step W D) s t).1 := by
  induction t with
  | zero => exact hs
  | succ t ih => exact hi _ ih

/-- La misma historia de sensor induce la misma memoria, incluso en otro mundo. -/
theorem no_copy {W : World X O U} {V : World Z O U} {D : Agent Q B O U}
    {p : X → Q} {r : Z → Q} (ha : Apart W V p r) (hh : Hits V D r)
    (s : Nat → X × Q × B) (hs : ∀ t, s (t+1) = step W D (s t))
    (hp : ∀ t, (s t).2.1 = p (s t).1)
    (z : Nat → Z) (hz : ∀ t, z (t+1) = V.move (z t) (D.act (s t).2 (W.obs (s t).1)))
    (ho : ∀ t, W.obs (s t).1 = V.obs (z t)) : False := by
  have he (t : Nat) : run (step V D) (z 0, (s 0).2) t = (z t, (s t).2) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [run, ih, hz t, hs t]
      simp only [step, ho t]
  obtain ⟨t, ht⟩ := hh (z 0, (s 0).2)
  rw [he t] at ht
  exact ha _ _ (ho t) ((hp t).symm.trans ht)

/-- Una propiedad de los mundos y sus sensores, independiente del controlador. -/
def CopiesBelow (W : World X O U) (V : World Z O U) (L : Nat) : Prop :=
  ∀ (x : Nat → X) (u : Nat → U) (d : Nat), 0 < d → d < L →
    (∀ t, x (t+1) = W.move (x t) (u t)) →
    (∀ t, x (t+d) = x t) → (∀ t, u (t+d) = u t) →
    (∀ a, ∃ t, x t = a) →
    ∃ z : Nat → Z, (∀ t, z (t+1) = V.move (z t) (u t)) ∧
                   (∀ t, W.obs (x t) = V.obs (z t))

private theorem repeat_in {S : Type} (l : List S) (f : Nat → S)
    (hf : ∀ i, f i ∈ l) : ∃ i j, i < j ∧ j ≤ l.length ∧ f i = f j := by
  apply Classical.byContradiction
  intro hn
  have nd : ((List.range (l.length+1)).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j _ hj hij
    rw [List.getElem_range, List.getElem_range]
    rw [List.length_range] at hj
    exact fun h => hn ⟨i, j, hij, by omega, h⟩
  have h := nd.length_le_of_subset (l₂ := l) (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact hf i)
  simp at h
  omega

theorem memory_bound {W : World X O U} {V : World Z O U} {D : Agent Q B O U}
    {p : X → Q} {r : Z → Q} {L : Nat} (ha : Apart W V p r)
    (hi : Inv W D p) (hh : Hits V D r) (hc : Covers W D)
    (hm : CopiesBelow W V L) (xs : List X) (bs : List B)
    (hx : ∀ x, x ∈ xs) (hb : ∀ b, b ∈ bs) (x₀ : X) (b₀ : B) :
    L ≤ xs.length * bs.length := by
  let l := xs.flatMap fun x => bs.map fun b => (x,b)
  have hl : l.length = xs.length * bs.length := by
    unfold l
    suffices ∀ ys : List X, (ys.flatMap fun x => bs.map fun b => (x,b)).length =
        ys.length * bs.length from this xs
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih => simp only [List.flatMap_cons, List.length_append,
        List.length_map, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
  let s := run (step W D) (x₀,p x₀,b₀)
  have hp (t : Nat) : (s t).2.1 = p (s t).1 := stays hi _ rfl t
  obtain ⟨i,j,hij,hj,he⟩ := repeat_in l (fun t => ((s t).1,(s t).2.2))
    (fun t => List.mem_flatMap.mpr ⟨_, hx _, List.mem_map.mpr ⟨_, hb _, rfl⟩⟩)
  have eq : s i = s j := by
    have ex : (s i).1 = (s j).1 := congrArg (@Prod.fst X B) he
    exact Prod.ext ex (Prod.ext (by rw [hp i, hp j, ex]) (congrArg (@Prod.snd X B) he))
  let v := fun t => s (i+t)
  have per (t : Nat) : v (t+(j-i)) = v t := by
    change s (i+(t+(j-i))) = s (i+t)
    rw [show i+(t+(j-i)) = j+t by omega]
    unfold s at *
    rw [run_add _ _ j, run_add _ _ i, eq]
  have next (t : Nat) : v (t+1) = step W D (v t) := rfl
  apply Classical.byContradiction
  intro hn
  rw [hl] at hj
  obtain ⟨z,hz,ho⟩ := hm (fun t => (v t).1)
      (fun t => D.act (v t).2 (W.obs (v t).1)) (j-i) (by omega) (by omega)
      (fun _ => rfl) (fun t => by rw [per t]) (fun t => by rw [per t])
      (fun a => hc (x₀,p x₀,b₀) a i)
  exact no_copy ha hh v next (fun t => hp (i+t)) z hz ho


/-- Cada acción por separado puede reproducirse en V por un cambio de posiciones.
    El cambio puede ser distinto para cada acción. -/
def CopiesEach (W : World X O U) (V : World Z O U) : Prop :=
  ∀ u, ∃ g : X → Z, (∀ x, W.obs x = V.obs (g x)) ∧
                    (∀ x, g (W.move x u) = V.move (g x) u)

/-- Sin memoria auxiliar, un giro crea un ciclo de longitud dos. Sin giros,
    una acción constante permite imitar todo el recorrido. -/
theorem no_aux {W : World X O U} {V : World Z O U} {D : Agent Q B O U}
    {p : X → Q} {r : Z → Q} [Subsingleton B] (x₀ : X) (b₀ : B)
    (third : ∀ a b : X, ∃ c, c ≠ a ∧ c ≠ b)
    (back : ∀ x u v, u ≠ v → W.move (W.move x u) v = x)
    (copy : CopiesEach W V) (ha : Apart W V p r)
    (hi : Inv W D p) (hh : Hits V D r) (hc : Covers W D) : False := by
  let s := run (step W D) (x₀,p x₀,b₀)
  let u := fun t => D.act (s t).2 (W.obs (s t).1)
  have hp (t : Nat) : (s t).2.1 = p (s t).1 := stays hi _ rfl t
  have move (t : Nat) : (s (t+1)).1 = W.move (s t).1 (u t) := rfl
  have same (t : Nat) : u t = u (t+1) := by
    apply Classical.byContradiction
    intro hn
    have ex : (s (t+2)).1 = (s t).1 := by
      rw [move (t+1), move t, back _ _ _ hn]
    have eq : s (t+2) = s t :=
      Prod.ext ex (Prod.ext (by rw [hp, hp, ex]) (Subsingleton.elim _ _))
    have trap (n : Nat) : s (t+n) = s t ∨ s (t+n) = s (t+1) := by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        change step W D (s (t+n)) = _ ∨ step W D (s (t+n)) = _
        rcases ih with h|h
        · exact Or.inr (congrArg (step W D) h)
        · exact Or.inl ((congrArg (step W D) h).trans eq)
    obtain ⟨c, h₁, h₂⟩ := third (s t).1 (s (t+1)).1
    obtain ⟨n, hn'⟩ := hc (x₀,p x₀,b₀) c t
    change (s (t+n)).1 = c at hn'
    rcases trap n with h|h
    · exact h₁ (hn'.symm.trans (congrArg Prod.fst h))
    · exact h₂ (hn'.symm.trans (congrArg Prod.fst h))
  have const (t : Nat) : u t = u 0 := by
    induction t with
    | zero => rfl
    | succ t ih => exact (same t).symm.trans ih
  obtain ⟨g, ho, hg⟩ := copy (u 0)
  apply no_copy ha hh s (fun _ => rfl) hp (fun t => g (s t).1) _ (fun t => ho _)
  intro t
  change g (s (t+1)).1 = V.move (g (s t).1) (u t)
  rw [move t, const t, hg]

namespace Four

abbrev P := Fin 4
def y (x : P) := decide (x.val ≥ 2)
def a (x : P) : P := (x+1)
def c (x : P) : P := x+3
def k (x : P) : P := match x.val with
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | _ => 2
def C : World P Bool Bool := ⟨y, fun x u => if u then c x else a x⟩
def K : World P Bool Bool := ⟨y, fun x u => if u then k x else a x⟩

-- A se imita con la identidad. Para B, se intercambian 0 y 1.
def swap01 (x : P) : P := if x = 0 then 1 else if x = 1 then 0 else x

theorem copies : CopiesEach C K := by
  intro u
  cases u with
  | false => exact ⟨id, by decide, by decide⟩
  | true => exact ⟨swap01, by decide, by decide⟩

theorem impossible (D : Agent P Unit Bool Bool) (r : P → P)
    (ha : Apart C K id r) (hi : Inv C D id) (hh : Hits K D r)
    (hc : Covers C D) : False :=
  no_aux 0 () (by decide) (by decide) copies ha hi hh hc


def r (x : P) : P := x+2

-- La tabla de E4. La mitad de q permite elegir qué fila de transición usar.
def F (q : P) (o u : Bool) : P :=
  if y q = o then C.move q u else r (K.move (r q) u)

-- Orden (q,y) = 00,01,10,11,20,21,30,31. A = false, B = true.
-- b = 0: 01000110.  b = 1: 11010010.
def policy (q : P) (b o : Bool) : Bool :=
  match q.val with
  | 0 => b || o
  | 1 => b && o
  | 2 => (!b) && o
  | _ => !o

def D : Agent P Bool Bool Bool where
  act s o := policy s.1 s.2 o
  update s o := (F s.1 o (policy s.1 s.2 o), s.2 ^^ o)

def Law (W : World P Bool Bool) (p : P → P) (f : P → Bool → Bool → P) :=
  ∀ x u, f (p x) (W.obs x) u = p (W.move x u)

theorem laws : Law C id F ∧ Law K r F := by
  unfold Law
  decide

theorem different : Apart C K id r := by
  unfold Apart
  decide

private theorem invBoth : Inv C D id ∧ Inv K D r := by
  constructor
  · rintro ⟨x,q,b⟩ h
    change q = x at h
    subst q
    exact laws.1 x (policy x b (y x))
  · rintro ⟨x,q,b⟩ h
    change q = r x at h
    subst q
    exact laws.2 x (policy (r x) b (y x))

def Aligned13 (W : World P Bool Bool) (p : P → P) :=
  ∀ (a q : P) (b : Bool), (run (step W D) (a,q,b) 13).2.1 = p (run (step W D) (a,q,b) 13).1

set_option maxHeartbeats 6000000 in
theorem hit13 : Aligned13 C id ∧ Aligned13 K r := by
  unfold Aligned13
  decide +kernel

-- Ocho observaciones consecutivas después del instante 13 bastan, incluso
-- al reiniciar el cómputo en cualquier estado intermedio.
def Full (W : World P Bool Bool) :=
  ∀ (a q : P) (b : Bool) (x : P), ∃ n : Fin 8, (run (step W D) (a,q,b) (13 + n.val)).1 = x

set_option maxHeartbeats 6000000 in
theorem fullBoth : Full C ∧ Full K := by
  unfold Full
  decide +kernel

theorem cover_of_full {W : World P Bool Bool} (h : Full W) : Covers W D := by
  intro s x t
  let v := run (step W D) s t
  obtain ⟨n, hn⟩ := h v.1 v.2.1 v.2.2 x
  exact ⟨13 + n.val, by rw [run_add]; exact hn⟩

theorem example_success :
    (Inv C D id ∧ Hits C D id ∧ Covers C D) ∧ (Inv K D r ∧ Hits K D r ∧ Covers K D) :=
  ⟨⟨invBoth.1, fun s => ⟨13, hit13.1 s.1 s.2.1 s.2.2⟩, cover_of_full fullBoth.1⟩,
   ⟨invBoth.2, fun s => ⟨13, hit13.2 s.1 s.2.1 s.2.2⟩, cover_of_full fullBoth.2⟩⟩


-- La separación usada en la cota inferior se deduce de las dos leyes de E4.
private def tab (a₀ a₁ a₂ a₃ : P) (x : P) : P :=
  match x.val with
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | _ => a₃

private theorem tab_all (g : P → P) : tab (g 0) (g 1) (g 2) (g 3) = g := by
  funext x
  have h : ∀ i : P, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases h x with h|h|h|h <;> rw [h] <;> rfl

private def Compatible (g : P → P) :=
    (∀ i j, g i = g j → i = j) ∧
    (∀ z, y (g z) = y z → ∀ u, C.move (g z) u = g (K.move z u))

private theorem check_tables :
    ∀ i j l m : P, Compatible (tab i j l m) → Apart C K id (tab i j l m) := by
  unfold Compatible Apart
  decide +kernel

theorem apart_of_laws (g : P → P) (inj : ∀ i j, g i = g j → i = j)
    (f : P → Bool → Bool → P) (hc : Law C id f) (hk : Law K g f) :
    Apart C K id g := by
  have ht := check_tables (g 0) (g 1) (g 2) (g 3)
  rw [tab_all] at ht
  apply ht
  refine ⟨inj, ?_⟩
  intro z h u
  have he : f (g z) (y (g z)) u = C.move (g z) u := hc (g z) u
  rw [← he, h]
  exact hk z u

def bare (f : P → Bool → Bool → P) (π : P → Bool → Bool) : Agent P Unit Bool Bool where
  act s o := π s.1 o
  update s o := (f s.1 o (π s.1 o), ())

/-- Todas las tablas compatibles de E4, sin preseleccionar las cuatro ni
    contar las políticas. La normalización identifica q con x en C4. -/
theorem zero_impossible (g : P → P) (inj : ∀ i j, g i = g j → i = j)
    (f : P → Bool → Bool → P) (hc : Law C id f) (hk : Law K g f)
    (π : P → Bool → Bool) :
    ¬ (Hits K (bare f π) g ∧ Covers C (bare f π)) := by
  rintro ⟨hh, hv⟩
  apply impossible (bare f π) g (apart_of_laws g inj f hc hk) _ hh hv
  rintro ⟨x,q,b⟩ h
  change q = x at h
  subst q
  exact hc x (π x (y x))


private theorem window {x : Nat → P} {d : Nat} (hd : 0 < d)
    (per : ∀ t, x (t+d) = x t) (all : ∀ a, ∃ t, x t = a) (i : Nat) (a : P) :
    ∃ j, j < d ∧ x (i+j) = a := by
  have shift (t m : Nat) : x (t+m*d) = x t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, per, ih]
  obtain ⟨t,ht⟩ := all a
  have le : i ≤ t+i*d := by
    have := Nat.mul_le_mul_left i hd
    rw [Nat.mul_one] at this
    omega
  let k := t+i*d-i
  refine ⟨k%d, Nat.mod_lt k hd, ?_⟩
  rw [← shift (i+k%d) (k/d), Nat.add_assoc, Nat.mul_comm (k/d) d, Nat.mod_add_div]
  rw [show i+k = t+i*d by unfold k; omega, shift, ht]

-- Una ventana de cinco posiciones cubre C4 si d ≤ 5. Los retornos con
-- d = 1, 2 o 4 implican vuelta al origen en cuatro pasos.
private theorem local_test :
    ∀ (x : P) (u v w h j : Bool),
    let b := C.move x u
    let e := C.move b v
    let f := C.move e w
    let g := C.move f h
    (f = x ∨ g = x ∨ C.move g j = x) →
    (∀ a : P, x = a ∨ b = a ∨ e = a ∨ f = a ∨ g = a) → u = v := by
  decide +kernel

theorem short_copied : CopiesBelow C K 6 := by
  intro x u d hd hl move per _ all
  have same (i : Nat) : u i = u (i+1) := by
    have ret : x (i+3) = x i ∨ x (i+4) = x i ∨ x (i+5) = x i := by
      have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases h with h|h|h|h|h <;> subst d
      · exact Or.inr (Or.inl (((per (i+3)).trans (per (i+2))).trans ((per (i+1)).trans (per i))))
      · exact Or.inr (Or.inl ((per (i+2)).trans (per i)))
      · exact Or.inl (per i)
      · exact Or.inr (Or.inl (per i))
      · exact Or.inr (Or.inr (per i))
    have cov : ∀ a, x i = a ∨ x (i+1) = a ∨ x (i+2) = a ∨ x (i+3) = a ∨ x (i+4) = a := by
      intro a
      obtain ⟨j,hj,he⟩ := window hd per all i a
      have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases h with h|h|h|h|h <;> subst j
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr he)))
    have h := local_test (x i) (u i) (u (i+1)) (u (i+2)) (u (i+3)) (u (i+4))
    dsimp only at h
    rw [← move i, ← move (i+1), ← move (i+2), ← move (i+3), ← move (i+4)] at h
    exact h ret cov
  have hu (t : Nat) : u t = u 0 := by
    induction t with
    | zero => rfl
    | succ t ih => exact (same t).symm.trans ih
  obtain ⟨g,ho,hg⟩ := copies (u 0)
  refine ⟨fun t => g (x t), ?_, fun t => ho _⟩
  intro t
  change g (x (t+1)) = K.move (g (x t)) (u t)
  rw [move, hu t, hg]

-- Un paseo de seis pasos: A B A A A A. Las posiciones son 0 1 0 1 2 3.
-- La posición de partida se elige como origen de la palabra periódica.
private def pos (i : Fin 6) : P := ⟨if i.val < 2 then i.val else i.val-2, by split <;> omega⟩
private def cmd (i : Fin 6) : Bool := decide (i.val = 1)
private def phase (t : Nat) : Fin 6 := ⟨t%6, by omega⟩

theorem six_separates : ¬ CopiesBelow C K 7 := by
  intro h
  have hstep : ∀ i : Fin 6, pos (i+1) = C.move (pos i) (cmd i) := by decide
  have hnext (t : Nat) : phase (t+1) = phase t + 1 := by
    apply Fin.ext
    change (t+1)%6 = (t%6+1)%6
    omega
  have hp (t : Nat) : phase (t+6) = phase t := by
    apply Fin.ext
    change (t+6)%6 = t%6
    omega
  have hall : ∀ a : P, ∃ i : Fin 6, pos (phase i.val) = a := by decide
  obtain ⟨z,hz,ho⟩ := h (fun t => pos (phase t)) (fun t => cmd (phase t)) 6
      (by decide) (by decide) (fun t => by rw [hnext]; exact hstep _)
      (fun t => by rw [hp]) (fun t => by rw [hp])
      (fun a => by obtain ⟨i,hi⟩ := hall a; exact ⟨i.val,hi⟩)
  have impossible_prefix : ∀ v : P, C.obs 0 = K.obs v →
      C.obs 1 = K.obs (a v) → C.obs 0 = K.obs (k (a v)) → False := by decide
  have h₁ := ho 1
  have h₂ := ho 2
  rw [hz 0] at h₁
  rw [hz 1, hz 0] at h₂
  exact impossible_prefix (z 0) (ho 0) h₁ h₂

/-- La cota no depende de la tabla de transición ni de la política seleccionadas.
    Basta preservar la alineación en C4, explorar C4 y alcanzar la de K4. -/
theorem two_states {B : Type} (b₀ : B) (bs : List B) (hb : ∀ b, b ∈ bs)
    (ctrl : Agent P B Bool Bool) (g : P → P) (ha : Apart C K id g)
    (hi : Inv C ctrl id) (hh : Hits K ctrl g) (hc : Covers C ctrl) :
    2 ≤ bs.length := by
  have h := memory_bound ha hi hh hc short_copied [0,1,2,3] bs (by decide) hb 0 b₀
  change 6 ≤ 4 * bs.length at h
  omega

/-- El mínimo auxiliar para C4/K4 en este modelo es dos estados.
    El testigo concreto alcanza ambas alineaciones a más tardar en el paso 13. -/
theorem one_bit_optimal :
    (∀ (B : Type) (_b₀ : B) (bs : List B), (∀ b, b ∈ bs) →
      ∀ (ctrl : Agent P B Bool Bool) (g : P → P), Apart C K id g →
      Inv C ctrl id → Hits K ctrl g → Covers C ctrl → 2 ≤ bs.length) ∧
    (Apart C K id r ∧ Law C id F ∧ Law K r F ∧
     (Inv C D id ∧ Aligned13 C id ∧ Covers C D) ∧
     (Inv K D r ∧ Aligned13 K r ∧ Covers K D)) :=
  ⟨fun _ b₀ => two_states b₀,
    different, laws.1, laws.2,
    ⟨invBoth.1, hit13.1, example_success.1.2.2⟩,
    ⟨invBoth.2, hit13.2, example_success.2.2.2⟩⟩

end Four
end E5

namespace Aud
open E5
variable {X Z O U M : Type}
structure Ctl (M O U : Type) where
  act : M → O → U
  upd : M → O → M
def st (W : World X O U) (D : Ctl M O U) (s : X × M) : X × M :=
  (W.move s.1 (D.act s.2 (W.obs s.1)), D.upd s.2 (W.obs s.1))

theorem rep {S : Type} (l : List S) (f : Nat → S)
    (hf : ∀ i, f i ∈ l) : ∃ i j, i < j ∧ j ≤ l.length ∧ f i = f j := by
  apply Classical.byContradiction
  intro hn
  have nd : ((List.range (l.length+1)).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j _ hj hij
    rw [List.getElem_range, List.getElem_range]
    rw [List.length_range] at hj
    exact fun h => hn ⟨i, j, hij, by omega, h⟩
  have h := nd.length_le_of_subset (l₂ := l) (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact hf i)
  simp at h
  omega

/-- Sin codificación p, r ni producto Q × B: G invariante, H alcanzado, separados. -/
theorem general {W : World X O U} {V : World Z O U} {D : Ctl M O U}
    (G : X × M → Prop) (H : Z × M → Prop) {L : Nat}
    (sep : ∀ x z m, W.obs x = V.obs z → G (x,m) → ¬ H (z,m))
    (inv : ∀ s, G s → G (st W D s))
    (hit : ∀ s, ∃ t, H (run (st V D) s t))
    (cov : ∀ s, G s → ∀ x t, ∃ n, (run (st W D) s (t+n)).1 = x)
    (hm : CopiesBelow W V L) (l : List (X × M)) (hl : ∀ s, G s → s ∈ l)
    (s₀ : X × M) (h₀ : G s₀) : L ≤ l.length := by
  let s := run (st W D) s₀
  have hG (t : Nat) : G (s t) := by
    induction t with
    | zero => exact h₀
    | succ t ih => exact inv _ ih
  obtain ⟨i,j,hij,hj,eq⟩ := rep l s (fun t => hl _ (hG t))
  let v := fun t => s (i+t)
  have per (t : Nat) : v (t+(j-i)) = v t := by
    change s (i+(t+(j-i))) = s (i+t)
    rw [show i+(t+(j-i)) = j+t by omega]
    unfold s at *
    rw [run_add _ _ j, run_add _ _ i, eq]
  apply Classical.byContradiction
  intro hn
  obtain ⟨z,hz,ho⟩ := hm (fun t => (v t).1)
      (fun t => D.act (v t).2 (W.obs (v t).1)) (j-i) (by omega) (by omega)
      (fun _ => rfl) (fun t => by rw [per t]) (fun t => by rw [per t])
      (fun a => cov s₀ h₀ a i)
  have he (t : Nat) : run (st V D) (z 0, (v 0).2) t = (z t, (v t).2) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [run, ih, hz t]
      have : v (t+1) = st W D (v t) := rfl
      rw [this]
      simp only [st, ho t]
  obtain ⟨t, ht⟩ := hit (z 0, (v 0).2)
  rw [he t] at ht
  exact sep (v t).1 (z t) (v t).2 (ho t) (hG (i+t)) ht

-- 1. Sin Apart: cero memoria auxiliar, C4 y K4, p = r = id, todo lo demás cierto.
open Four
def D0 : Agent P Unit Bool Bool where
  act _ _ := false
  update s o := (if y s.1 = o then a s.1 else 0, ())
def al (W : World P Bool Bool) := ∀ x q : P, (run (step W D0) (x,q,()) 5).2.1 = (run (step W D0) (x,q,()) 5).1
def cv (W : World P Bool Bool) := ∀ x q z : P, ∃ n : Fin 4, (run (step W D0) (x,q,()) n.val).1 = z
theorem noApart : ¬ Apart C K id id ∧
    (Inv C D0 id ∧ Hits C D0 id ∧ Covers C D0) ∧ (Inv K D0 id ∧ Hits K D0 id ∧ Covers K D0) := by
  have h1 : al C := by unfold al; decide +kernel
  have h2 : al K := by unfold al; decide +kernel
  have c1 : cv C := by unfold cv; decide +kernel
  have c2 : cv K := by unfold cv; decide +kernel
  have i1 : ∀ x : P, (step C D0 (x,x,())).2.1 = (step C D0 (x,x,())).1 := by decide +kernel
  have i2 : ∀ x : P, (step K D0 (x,x,())).2.1 = (step K D0 (x,x,())).1 := by decide +kernel
  refine ⟨by unfold Apart; decide, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x,q,b⟩ h; cases h; exact i1 _
  · exact fun s => ⟨5, h1 s.1 s.2.1⟩
  · intro s x t; obtain ⟨n,hn⟩ := c1 (run (step C D0) s t).1 (run (step C D0) s t).2.1 x
    exact ⟨n.val, by rw [run_add]; exact hn⟩
  · rintro ⟨x,q,b⟩ h; cases h; exact i2 _
  · exact fun s => ⟨5, h2 s.1 s.2.1⟩
  · intro s x t; obtain ⟨n,hn⟩ := c2 (run (step K D0) s t).1 (run (step K D0) s t).2.1 x
    exact ⟨n.val, by rw [run_add]; exact hn⟩

-- 2. Seis estados totales, no ocho (T máximo 5).
abbrev S6 := Fin 6
def dC (m : S6) : P := match m.val with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 2 | _ => 3
def dK (m : S6) : P := match m.val with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 1 | _ => 0
def T6 (m : S6) (o : Bool) : Bool × S6 := match m.val, o with
  | 0, false => (true,1)  | 0, true => (false,2)
  | 1, false => (false,3) | 1, true => (true,2)
  | 2, false => (true,1)  | 2, true => (true,3)
  | 3, false => (false,4) | 3, true => (false,0)
  | 4, false => (false,3) | 4, true => (false,5)
  | _, false => (true,1)  | _, true => (false,0)
def D6 : Ctl S6 Bool Bool := ⟨fun m o => (T6 m o).1, fun m o => (T6 m o).2⟩
def Good (W : World P Bool Bool) (d : S6 → P) : Prop :=
  (∀ m, d (st W D6 (d m,m)).2 = (st W D6 (d m,m)).1) ∧
  (∀ x m, d (run (st W D6) (x,m) 5).2 = (run (st W D6) (x,m) 5).1) ∧
  (∀ x m z, ∃ n : Fin 12, (run (st W D6) (x,m) n.val).1 = z)
theorem six : (∀ m, y (dC m) ≠ y (dK m)) ∧ Good C dC ∧ Good K dK := by
  unfold Good; decide +kernel
end Aud
#print axioms Aud.general
#print axioms Aud.noApart
#print axioms Aud.six
