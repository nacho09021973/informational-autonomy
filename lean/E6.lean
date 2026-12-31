/-
E6 · Estados totales para identificar el mundo y la posición durante la exploración
Lean 4.37.1. Requiere solo E5.lean de informational-autonomy (main, d271c154)
y la biblioteca estándar. Desde la carpeta que contiene ambos archivos:

  d=$(mktemp -d)
  lean -o "$d/E5.olean" E5.lean && LEAN_PATH="$d" lean E6.lean

Modelo. Un único controlador determinista estacionario ve su estado s y
el sensor actual y. Produce una acción, un nuevo estado y una estimación
del par (mundo, posición) antes del movimiento. No hay reloj ni azar.
Desde todo inicio se exige exactitud permanente a partir de algún instante
y visitas recurrentes a cada posición. No tiene que anunciar ese instante.

Cota. Para cada mundo i, todo recorrido periódico que lo cubre y tiene
periodo < L i puede ser reproducido por algún otro mundo bajo las mismas
acciones y observaciones. Entonces ∑ L i ≤ |S| · |O|. La cota mide estados
internos. Deja fuera el coste de las tablas y del lector.
Las posiciones pueden tener tipos diferentes en mundos distintos.

Idea. Después del transitorio, repetir (s,y) en el mismo mundo obliga a
repetir la posición. Se cierra así un recorrido que no admite copia, porque
una copia engañaría para siempre al lector iniciado en el mismo estado.
Cada mundo necesita L i pares distintos y los mundos no pueden compartirlos.
La prueba prescinde de una descomposición de S y de la hipótesis Apart de E5.
Para C4/K4 se necesitan cinco estados y se exhibe un controlador de ese tamaño.
Siete es el plazo exacto de esta tabla. La optimalidad probada es la del número
de estados. La política y el lector son fijos y se suministran por diseño.
-/
import E5

namespace E6
open E5

variable {I S O U : Type} {X : I → Type}

/-- Un estado interno arbitrario. La lectura no recibe la posición verdadera. -/
structure Machine (X : I → Type) (S O U : Type) where
  act : S × O → U
  update : S × O → S
  read : S × O → Sigma X

def view {A : Type} (V : World A O U) (v : A × S) : S × O :=
  (v.2, V.obs v.1)

def advance {A : Type} (V : World A O U) (D : Machine X S O U)
    (v : A × S) : A × S :=
  (V.move v.1 (D.act (view V v)), D.update (view V v))

variable (W : ∀ i, World (X i) O U) (D : Machine X S O U)

def Correct (i : I) (v : X i × S) : Prop :=
  D.read (view (W i) v) = ⟨i,v.1⟩

def Solves : Prop :=
  ∀ (i : I) (v : X i × S),
    (∃ T, ∀ n, Correct W D i (run (advance (W i) D) v (T+n))) ∧
    (∀ a t, ∃ n, (run (advance (W i) D) v (t+n)).1 = a)

/-- El rival y su posición de arranque pueden depender del recorrido.
    La trayectoria rival no tiene por qué cubrir su mundo ni tener periodo d. -/
def ShortCopies (L : I → Nat) : Prop :=
  ∀ (i : I) (x : Nat → X i) (u : Nat → U) (d : Nat), 0 < d → d < L i →
    (∀ t, x (t+1) = (W i).move (x t) (u t)) →
    (∀ t, x (t+d) = x t) → (∀ t, u (t+d) = u t) →
    (∀ a, ∃ t, x t = a) →
    ∃ j, j ≠ i ∧ ∃ z : Nat → X j,
      (∀ t, z (t+1) = (W j).move (z t) (u t)) ∧
      (∀ t, (W i).obs (x t) = (W j).obs (z t))

variable {W D}

private theorem no_imitation (ok : Solves W D) {i j : I} (ne : j ≠ i)
    (v : Nat → X i × S) (stepV : ∀ t, v (t+1) = advance (W i) D (v t))
    (right : ∀ t, Correct W D i (v t)) (z : Nat → X j)
    (hz : ∀ t, z (t+1) = (W j).move (z t) (D.act (view (W i) (v t))))
    (ho : ∀ t, (W i).obs (v t).1 = (W j).obs (z t)) : False := by
  have eq (t : Nat) :
      run (advance (W j) D) (z 0, (v 0).2) t = (z t, (v t).2) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [run, ih, hz t, stepV t]
      simp only [advance, view, ho t]
  obtain ⟨T,ht⟩ := (ok j (z 0, (v 0).2)).1
  have hj := ht 0
  rw [Nat.add_zero, eq] at hj
  have hi := right T
  simp only [Correct, view, ho T] at hi hj
  exact ne (Sigma.mk.inj (hj.symm.trans hi)).1

/-- Se usa una ventana correcta. No hace falta esperar a entrar en un ciclo. -/
private theorem distinct_window {L : I → Nat} (short : ShortCopies W L)
    (ok : Solves W D) (i : I) (s : X i × S)
    (right : ∀ n, Correct W D i (run (advance (W i) D) s n))
    (a b : Nat) (hab : a < b) (hb : b < L i) :
    view (W i) (run (advance (W i) D) s a) ≠
    view (W i) (run (advance (W i) D) s b) := by
  intro same
  let f := advance (W i) D
  have labels := (right a).symm.trans ((congrArg D.read same).trans (right b))
  have he : run f s a = run f s b :=
    Prod.ext (eq_of_heq (Sigma.mk.inj labels).2) (congrArg (@Prod.fst S O) same)
  let v := fun t => run f s (a+t)
  have per (t : Nat) : v (t+(b-a)) = v t := by
    unfold v
    rw [show a+(t+(b-a)) = b+t by omega, run_add f s b, run_add f s a, he]
  obtain ⟨j,ne,z,hz,ho⟩ := short i (fun t => (v t).1)
    (fun t => D.act (view (W i) (v t))) (b-a) (by omega) (by omega)
    (fun _ => rfl) (fun t => by rw [per t]) (fun t => by rw [per t])
    (fun x => (ok i s).2 x a)
  exact no_imitation ok ne v (fun _ => rfl) (fun t => right (a+t)) z hz ho


private theorem rows_for {L : I → Nat} (short : ShortCopies W L)
    (ok : Solves W D) (i : I) (s : X i × S) :
    ∃ rows : List (S × O), rows.length = L i ∧ rows.Nodup ∧
      ∀ p ∈ rows, (D.read p).1 = i := by
  obtain ⟨T,ht⟩ := (ok i s).1
  let f := advance (W i) D
  let start := run f s T
  have right (n : Nat) : Correct W D i (run f start n) := by
    unfold start
    rw [← run_add]
    exact ht n
  let row := fun n => view (W i) (run f start n)
  refine ⟨(List.range (L i)).map row, by simp, ?_, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro a b _ hb hab
    rw [List.getElem_range, List.getElem_range]
    rw [List.length_range] at hb
    exact distinct_window short ok i start right a b hab hb
  · intro p hp
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hp
    exact congrArg Sigma.fst (right n)

/-- Los pares de mundos diferentes son disjuntos porque el lector es único. -/
private theorem count_rows {A : Type} (label : A → I) (L : I → Nat)
    (rows : I → List A) (hr : ∀ i, (rows i).length = L i ∧
      (rows i).Nodup ∧ ∀ p ∈ rows i, label p = i)
    (ids : List I) (nd : ids.Nodup) :
    (ids.flatMap rows).length = (ids.map L).sum ∧ (ids.flatMap rows).Nodup := by
  induction ids with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨len,unique⟩ := ih tail
    rw [List.flatMap_cons, List.length_append, (hr i).1, len, List.map_cons,
        List.sum_cons, List.nodup_append]
    refine ⟨rfl,(hr i).2.1,unique,?_⟩
    intro p hp q hq he
    obtain ⟨j,hj,hq'⟩ := List.mem_flatMap.mp hq
    have hij := ((hr i).2.2 p hp).symm.trans ((congrArg label he).trans ((hr j).2.2 q hq'))
    exact fresh (hij.symm ▸ hj)

/-- Para obtener los cardinales, enumérese cada estado y sensor una sola vez.
    La cota vale para cualquier lista de mundos distintos, incluida la familia entera. -/
theorem memory_bound {L : I → Nat} (short : ShortCopies W L)
    (ok : Solves W D) (x₀ : ∀ i, X i) (s₀ : S)
    (ids : List I) (nd : ids.Nodup) (states : List S) (sensors : List O)
    (hs : ∀ s, s ∈ states) (ho : ∀ o, o ∈ sensors) :
    (ids.map L).sum ≤ states.length * sensors.length := by
  have ex := fun i => rows_for short ok i (x₀ i,s₀)
  let rows := fun i => Classical.choose (ex i)
  obtain ⟨len,unique⟩ := count_rows (fun p => (D.read p).1) L rows
    (fun i => Classical.choose_spec (ex i)) ids nd
  let pairs := states.flatMap fun s => sensors.map fun o => (s,o)
  have size : pairs.length = states.length * sensors.length := by
    unfold pairs
    suffices ∀ l : List S, (l.flatMap fun s => sensors.map fun o => (s,o)).length =
        l.length * sensors.length from this states
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
  rw [← len, ← size]
  apply unique.length_le_of_subset
  rintro ⟨s,o⟩ _
  exact List.mem_flatMap.mpr ⟨s,hs s,List.mem_map.mpr ⟨o,ho o,rfl⟩⟩


namespace Four
open E5.Four

-- false = C4, true = K4. En ambos mundos false = A, true = B.
abbrev Positions : Bool → Type := fun _ => P
def worlds (i : Bool) : World (Positions i) Bool Bool := if i then K else C
def limit (i : Bool) : Nat := if i then 4 else 6

/-- Cuatro posiciones distintas no caben en un periodo de longitud 1, 2 o 3. -/
private theorem four_needed (x : Nat → P) (d : Nat) (hd : 0 < d)
    (per : ∀ t, x (t+d) = x t) (all : ∀ a, ∃ t, x t = a) : 4 ≤ d := by
  have shift (t m : Nat) : x (t+m*d) = x t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, per, ih]
  have sub : List.finRange 4 ⊆ (List.range d).map x := by
    intro a _
    obtain ⟨t,ht⟩ := all a
    refine List.mem_map.mpr ⟨t%d,List.mem_range.mpr (Nat.mod_lt t hd),?_⟩
    rw [← shift (t%d) (t/d), Nat.mul_comm (t/d) d, Nat.mod_add_div, ht]
  simpa using (List.nodup_finRange 4).length_le_of_subset sub

/-- E5 da seis para C4 frente a K4. Para K4 basta contar posiciones. -/
theorem short : ShortCopies worlds limit := by
  intro i x u d hd hl move per pu all
  cases i with
  | false =>
    exact ⟨true, by decide, E5.Four.short_copied x u d hd hl move per pu all⟩
  | true =>
    exact False.elim (Nat.not_lt_of_ge (four_needed x d hd per all) hl)

/-- Un controlador arbitrario, con cualquier codificación de memoria y salida. -/
theorem at_least_five {M : Type} (ctrl : Machine Positions M Bool Bool)
    (ok : Solves worlds ctrl) (s₀ : M) (states : List M) (hs : ∀ s, s ∈ states) :
    5 ≤ states.length := by
  have h := memory_bound short ok (fun _ => 0) s₀ [false,true] (by decide)
    states [false,true] hs (by decide)
  change 10 ≤ states.length * 2 at h
  omega

abbrev Mem := Fin 5

-- Cada fila devuelve (acción, estado siguiente, mundo estimado, posición actual).
-- En el orden de las columnas y = 0, y = 1:
--   0    B 4 C 0     A 0 C 3
--   1    A 2 C 0     A 0 C 2
--   2    A 1 C 1     A 3 K 2
--   3    B 4 K 0     A 3 K 3
--   4    A 2 K 1     A 1 C 3
private def table (p : Mem × Bool) : Bool × Mem × Bool × P :=
  match p.1.val, p.2 with
  | 0, false => (true, 4, false, 0)
  | 0, true  => (false,0, false, 3)
  | 1, false => (false,2, false, 0)
  | 1, true  => (false,0, false, 2)
  | 2, false => (false,1, false, 1)
  | 2, true  => (false,3, true,  2)
  | 3, false => (true, 4, true,  0)
  | 3, true  => (false,3, true,  3)
  | _, false => (false,2, true,  1)
  | _, true  => (false,1, false, 3)

def five : Machine Positions Mem Bool Bool where
  act p := (table p).1
  update p := (table p).2.1
  read p := ⟨(table p).2.2.1, (table p).2.2.2⟩

abbrev orbit (i : Bool) (x : P) (s : Mem) := run (advance (worlds i) five) (x,s)

-- Se certifican los dos componentes de la salida sin decidir igualdad dependiente.
private def matchesAt (i : Bool) (x : P) (s : Mem) (n : Nat) : Prop :=
  let v := orbit i x s n
  let r := five.read (view (worlds i) v)
  r.1 = i ∧ r.2 = v.1

theorem seven : ∀ i x s, Correct worlds five i (orbit i x s 7) := by
  have check : ∀ (i : Bool) (x : P) (s : Mem), matchesAt i x s 7 := by
    unfold matchesAt
    decide +kernel
  intro i x s
  have pair_eq (r : Sigma Positions) (a : P) (h : r.1 = i ∧ r.2 = a) :
      r = ⟨i,a⟩ := by
    rcases r with ⟨j,b⟩
    change j = i ∧ b = a at h
    rw [h.1,h.2]
  exact pair_eq _ _ (check i x s)

theorem six_not_enough_for_this_table : ∃ (i : Bool) (x : P) (s : Mem),
    ¬ Correct worlds five i (orbit i x s 6) := by
  have bad : ∃ (i : Bool) (x : P) (s : Mem), ¬ matchesAt i x s 6 := by
    unfold matchesAt
    decide +kernel
  obtain ⟨i,x,s,h⟩ := bad
  refine ⟨i,x,s,?_⟩
  intro he
  apply h
  unfold Correct at he
  unfold matchesAt
  dsimp only
  rw [he]
  exact ⟨rfl,rfl⟩

/-- Cada ventana de seis instantes a partir de t = 7 contiene las cuatro posiciones.
    Los ciclos (posición, estado) desde el inicio de su fase recurrente son
    C4: (0,0) (3,4) (0,1) (1,2) (2,1) (3,0).
    K4: (0,3) (1,4) (2,2) (3,3). -/
theorem visits : ∀ (i : Bool) (x : P) (s : Mem) (a : P),
    ∃ n : Fin 6, (orbit i x s (7+n.val)).1 = a := by
  decide +kernel

/-- En el paso siete el periodo mínimo del estado conjunto (posición, memoria)
    ya es seis en C4 y cuatro en K4, para todos los inicios. -/
theorem periods : ∀ (i : Bool) (x : P) (s : Mem),
    orbit i x s (7 + limit i) = orbit i x s 7 ∧
    ∀ d : Fin 6, 0 < d.val → d.val < limit i →
      orbit i x s (7 + d.val) ≠ orbit i x s 7 := by
  decide +kernel

/-- La corrección vale en todos los pasos posteriores, sin señal de parada. -/
theorem from_seven (i : Bool) (v : P × Mem) (n : Nat) :
    Correct worlds five i (run (advance (worlds i) five) v (7+n)) := by
  rw [Nat.add_comm 7 n, run_add]
  let w := run (advance (worlds i) five) v n
  exact seven i w.1 w.2

/-- Reiniciar la prueba en cualquier estado intermedio no reinicia la máquina. -/
theorem works : Solves worlds five := by
  intro i v
  constructor
  · exact ⟨7, from_seven i v⟩
  · intro a t
    let w := run (advance (worlds i) five) v t
    obtain ⟨n,h⟩ := visits i w.1 w.2 a
    exact ⟨7+n.val, by rw [run_add]; exact h⟩

/-- Mínimo exacto. Los estados de un controlador finito se pueden numerar;
    el teorema at_least_five también admite cualquier tipo enumerado no vacío. -/
theorem five_optimal :
    (∀ n : Nat, 0 < n → ∀ ctrl : Machine Positions (Fin n) Bool Bool,
      Solves worlds ctrl → 5 ≤ n) ∧
    (∃ ctrl : Machine Positions (Fin 5) Bool Bool, Solves worlds ctrl) := by
  refine ⟨?_,⟨five,works⟩⟩
  intro n hn ctrl ok
  simpa using at_least_five ctrl ok ⟨0,hn⟩ (List.finRange n) List.mem_finRange

end Four
end E6

#print axioms E6.memory_bound
#print axioms E6.Four.at_least_five
#print axioms E6.Four.from_seven
#print axioms E6.Four.periods
#print axioms E6.Four.six_not_enough_for_this_table
#print axioms E6.Four.visits
#print axioms E6.Four.five_optimal
