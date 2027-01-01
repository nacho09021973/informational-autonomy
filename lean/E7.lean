/-
E7 · Qué puede certificar un observador acerca de su propio detector
Exploración matemática. Lean 4.37.1, solo Std. Comprobar con
  lean -DwarningAsError=true E7.lean

La fila móvil ejecuta un programa de cinta. Un marcador selecciona el origen
de esa fila. Un canal devuelve la señal a una celda fija. El tiempo no es
entrada de la regla. La inversa se define incluso para configuraciones que
no codifican un cálculo. La preparación tiene soporte finito en Z².

Los resultados lógicos precisan hipótesis sobre el sistema de pruebas.
Este fichero no contiene un verificador concreto de PA, ZFC o Lean.

Lectura de los resultados
• Grid.local_both y Grid.reversible. Radio uno (vecindad de Moore) para
  la regla y su inversa. No hay bordes, reloj externo ni oráculo.
• Tape.timing. Solo una respuesta true con cabezal en el origen en el paso k
  puede activar la celda fija en el instante 2k+1. Los índices empiezan en 0.
  Cada programa fija una regla homogénea con alfabeto finito. Si P.n = n,
  hay 4(n+2) símbolos en la cinta codificada y 4·(4(n+2))² estados por celda.
  La entrada w está escrita en unario en una fila del vacío. No se supone
  una sola regla universal para todos los programas ni un entorno térmico.
• Logic.detector_G2. Si el cálculo busca pruebas de contradicción y la teoría
  verifica internamente la implicación pertinente, la consistencia impide
  probar el silencio. La sola consistencia no excluye probar la negación.
• Diagonal.independent. Experimento distinto: búsqueda de las pruebas de
  ambas respuestas, con el código del propio buscador como entrada. Sus dos
  hipótesis se llaman Searches y FiniteEvidence. No se deduce de G2 solo.
• Resource.unbounded_visits. Si también se certifican los bucles finitos
  sin aceptación, el cálculo de ese buscador visita infinitas casillas.
• Control.probe comprueba la red con una máquina de cuatro estados.
  Es una prueba de transporte, no una implementación de un buscador de PA.

Alcance pendiente
En una aplicación aritmética hay que elegir una codificación efectiva de
programas y fórmulas, un verificador concreto y su compilación a Tape.Program.
Para G2 hay que probar el campo internal dentro de la teoría elegida.
Para la diagonal bilateral hay que justificar las reglas de certificación y
el buscador. Check es una función matemática; su tipo por sí solo no obliga
a que sea computable. Searches sí exige un programa físico para los juicios.
No se afirma novedad ni una limitación para toda teoría más fuerte.

Antecedentes de los métodos, sin atribución de prioridad para esta síntesis
• Gödel y Löb, condiciones de derivabilidad y lema diagonal:
  https://plato.stanford.edu/entries/goedel-incompleteness/
• Toffoli (1977), simulación reversible en una dimensión adicional:
  https://doi.org/10.1016/S0022-0000(77)80007-X
• Yedidia y Aaronson, máquinas y límites de las demostraciones formales:
  https://arxiv.org/abs/1605.04343
-/
import Std

namespace E7

def run {A : Type} (f : A → A) (v : A) : Nat → A
  | 0 => v
  | t+1 => f (run f v t)

theorem run_add {A : Type} (f : A → A) (v : A) (n k : Nat) :
    run f v (n+k) = run f (run f v n) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,run,ih]; rfl

/-! 1. Extensión reversible de una regla unidimensional de radio uno. -/
namespace Grid

structure Rule (A : Type) where
  blank : A
  localStep : A → A → A → A
  quiet : localStep blank blank blank = blank
  test : A → Bool

structure Cell (A : Type) where
  cur : A
  old : A
  mark : Bool
  wire : Bool

abbrev Plane (A : Type) := Int → Int → Cell A

variable {A : Type} [DecidableEq A] (r : Rule A)

def swap (a b x : A) : A := if x = a then b else if x = b then a else x

private theorem twice (a b x : A) : swap a b (swap a b x) = x := by
  unfold swap
  by_cases hx : x = a
  · subst x; by_cases h : b = a <;> simp [h]
  · by_cases h : x = b <;> simp_all

def row (v : Int → A) (x : Int) : A :=
  r.localStep (v (x-1)) (v x) (v (x+1))

-- La primera coordenada es la altura, la segunda la posición en la cinta.
def step (g : Plane A) (j x : Int) : Cell A :=
  ⟨swap r.blank (row r (fun i => (g (j-1) i).cur) x) (g j x).old,
   (g j x).cur, (g (j-1) x).mark,
   (g (j+1) x).wire ^^ ((g j x).mark && r.test (g j x).cur)⟩

def back (g : Plane A) (j x : Int) : Cell A :=
  ⟨(g j x).old,
   swap r.blank (row r (fun i => (g (j-1) i).old) x) (g j x).cur,
   (g (j+1) x).mark,
   (g (j-1) x).wire ^^ ((g j x).mark && r.test (g (j-1) x).old)⟩

theorem reversible (g : Plane A) :
    back r (step r g) = g ∧ step r (back r g) = g := by
  constructor <;> funext j x <;>
    simp [step,back,twice]


/-- Las dos reglas dependen solo de la caja de radio uno en la norma del máximo. -/
theorem local_both (g h : Plane A) (j x : Int)
    (same : ∀ i y, j-1 ≤ i → i ≤ j+1 → x-1 ≤ y → y ≤ x+1 → g i y = h i y) :
    step r g j x = step r h j x ∧ back r g j x = back r h j x := by
  have a := same (j-1) (x-1) (by omega) (by omega) (by omega) (by omega)
  have b := same (j-1) x (by omega) (by omega) (by omega) (by omega)
  have c := same (j-1) (x+1) (by omega) (by omega) (by omega) (by omega)
  have d := same j x (by omega) (by omega) (by omega) (by omega)
  have e := same (j+1) x (by omega) (by omega) (by omega) (by omega)
  simp only [step,back,row,a,b,c,d,e,and_self]

def empty : Cell A := ⟨r.blank,r.blank,false,false⟩

theorem vacuum : step r (fun _ _ => empty r) = fun _ _ => empty r := by
  funext j x
  simp [step,empty,row,r.quiet,swap]

def seed (v : Int → A) (j x : Int) : Cell A :=
  ⟨if j = 0 then v x else r.blank, r.blank, decide (j = 0 ∧ x = 0), false⟩

def state (v : Int → A) := run (step r) (seed r v)
def lamp (v : Int → A) (n : Nat) := (state r v n 0 0).wire

variable (v : Int → A)

private theorem ahead (n : Nat) (j x : Int) (h : (n : Int) < j) :
    (state r v n j x).cur = r.blank ∧ (state r v n j x).old = r.blank := by
  induction n generalizing j x with
  | zero => simp [state,run,seed,show j ≠ 0 by omega]
  | succ n ih =>
    have below (i : Int) := (ih (j-1) i (by omega)).1
    change (step r (state r v n) j x).cur = _ ∧ (step r (state r v n) j x).old = _
    simp [step,row,below,(ih j x (by omega)).1,(ih j x (by omega)).2,r.quiet,swap]

theorem front (n : Nat) (x : Int) :
    (state r v n n x).cur = run (row r) v n x := by
  induction n generalizing x with
  | zero => simp [state,run,seed]
  | succ n ih =>
    change (step r (state r v n) (↑(n+1 : Nat)) x).cur = row r (run (row r) v n) x
    have old := (ahead r v n ((n:Int)+1) x (by omega)).2
    simp [step, old, swap, row, ih]

theorem marker (n : Nat) (j : Int) :
    (state r v n j 0).mark = decide (j = (n : Int)) := by
  induction n generalizing j with
  | zero => simp [state,run,seed]
  | succ n ih =>
    change (state r v n (j-1) 0).mark = _
    rw [ih]
    simp [show (j-1 = (n:Int)) ↔ j = (↑(n+1 : Nat)) by omega]

/-- Ningún residuo de otra fila da una falsa alarma. -/
private theorem returning (n j : Nat) :
    (state r v n j 0).wire = true ↔
      ∃ k : Nat, k < n ∧ 2*k+1 = n+j ∧ r.test (run (row r) v k 0) = true := by
  induction n generalizing j with
  | zero => simp [state,run,seed]
  | succ n ih =>
    change ((state r v n (↑j+1) 0).wire ^^
      ((state r v n j 0).mark && r.test (state r v n j 0).cur)) = true ↔ _
    rw [marker, ← Int.natCast_succ]
    by_cases e : j = n
    · subst j
      have off : (state r v n (↑(n+1 : Nat)) 0).wire = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨k,hk,hkn,_⟩ := (ih (n+1)).mp h
        omega
      rw [off,front]
      simp only [decide_true, Bool.true_and, Bool.false_xor]
      constructor
      · intro h; exact ⟨n,by omega,by omega,h⟩
      · rintro ⟨k,_,he,h⟩
        rwa [show k = n by omega] at h
    · have h : (j:Int) ≠ n := by omega
      simp only [h,decide_false,Bool.false_and,Bool.xor_false,ih]
      constructor <;> rintro ⟨k,hk,he,ht⟩ <;> exact ⟨k,by omega,by omega,ht⟩

theorem at_origin (n : Nat) :
    lamp r v n = true ↔ ∃ k : Nat, n = 2*k+1 ∧ r.test (run (row r) v k 0) = true := by
  have h := returning r v n 0
  simp only [Int.natCast_zero, Nat.add_zero] at h
  unfold lamp
  rw [h]
  constructor
  · rintro ⟨k,_,he,ht⟩; exact ⟨k,he.symm,ht⟩
  · rintro ⟨k,he,ht⟩; exact ⟨k,by omega,he.symm,ht⟩

end Grid


/-! 2. Cinta binaria, origen marcado y control finito. Una respuesta definitiva
detiene la máquina simulada. La dinámica de la red sigue siendo biyectiva. -/
namespace Tape

inductive Dir where
  | left | stay | right
  deriving DecidableEq

def shift : Dir → Int
  | .left => -1
  | .stay => 0
  | .right => 1

structure Program where
  n : Nat
  start : Fin (n+1)
  answer : Fin (n+1) → Option Bool
  delta : Fin (n+1) → Bool → Bool → Fin (n+1) × Bool × Dir

variable (P : Program)
abbrev Q := Fin (P.n+1)

structure Config where
  pos : Int
  q : Q P
  tape : Int → Bool

def init (w : Nat) : Config P :=
  ⟨0,P.start,fun x => decide (1 ≤ x ∧ x ≤ (w:Int))⟩

def instr (q : Q P) (b home : Bool) : Q P × Bool × Dir :=
  if (P.answer q).isSome then (q,b,.stay) else P.delta q b home

def tick (c : Config P) : Config P :=
  let d := instr P c.q (c.tape c.pos) (decide (c.pos = 0))
  ⟨c.pos + shift d.2.2, d.1, fun x => if x = c.pos then d.2.1 else c.tape x⟩

def cpu (w : Nat) := run (tick P) (init P w)

def replies (w : Nat) (b : Bool) : Prop :=
  ∃ t, (cpu P w t).pos = 0 ∧ P.answer (cpu P w t).q = some b

private theorem fixed {c : Config P} {b : Bool} (h : P.answer c.q = some b) :
    tick P c = c := by
  have ht : (fun x => if x = c.pos then c.tape c.pos else c.tape x) = c.tape := by
    funext x
    split <;> simp_all
  simp [tick,instr,h,shift,ht]

private theorem forever (w t : Nat) (b : Bool) (h : P.answer (cpu P w t).q = some b)
    (k : Nat) : cpu P w (t+k) = cpu P w t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tick P (cpu P w (t+k)) = _
    rw [ih,fixed P h]

theorem exclusive (w : Nat) : replies P w false → ¬ replies P w true := by
  rintro ⟨i,_,hi⟩ ⟨j,_,hj⟩
  rcases Nat.le_total i j with h|h
  · have e := forever P w i false hi (j-i)
    rw [show i+(j-i) = j by omega] at e
    rw [e,hi] at hj; contradiction
  · have e := forever P w j true hj (i-j)
    rw [show j+(i-j) = i by omega] at e
    rw [e,hj] at hi; contradiction

-- En la fila, cada símbolo guarda un bit, la marca de origen y un posible cabezal.
abbrev Sym := Bool × Bool × Option (Q P)
def encode (c : Config P) (i : Int) : Sym P :=
  (c.tape i, decide (i = 0), if i = c.pos then some c.q else none)

def write (a : Sym P) : Bool :=
  match a.2.2 with
  | none => a.1
  | some q => (instr P q a.1 a.2.1).2.1

def fromDir (a : Sym P) (dir : Dir) : Option (Q P) :=
  match a.2.2 with
  | none => none
  | some q =>
    let d := instr P q a.1 a.2.1
    if d.2.2 = dir then some d.1 else none

def signal (a : Sym P) : Bool :=
  match a.2.2 with
  | none => false
  | some q => decide (P.answer q = some true)

def rule : Grid.Rule (Sym P) where
  blank := (false,false,none)
  localStep l a r := (write P a, a.2.1,
     (fromDir P a .stay).or ((fromDir P l .right).or (fromDir P r .left)))
  quiet := rfl
  test := signal P

private theorem incoming (c : Config P) (i : Int) (dir : Dir) :
    fromDir P (encode P c i) dir =
      if i = c.pos ∧ (instr P c.q (c.tape c.pos) (decide (c.pos = 0))).2.2 = dir
        then some (instr P c.q (c.tape c.pos) (decide (c.pos = 0))).1 else none := by
  by_cases h : i = c.pos <;> simp [encode,fromDir,h]

theorem one_tick (c : Config P) :
    Grid.row (rule P) (encode P c) = encode P (tick P c) := by
  funext i
  apply Prod.ext
  · change write P (encode P c i) = (tick P c).tape i
    by_cases h : i = c.pos <;> simp [tick,write,encode,h]
  apply Prod.ext
  · rfl
  change (fromDir P (encode P c i) .stay).or
      ((fromDir P (encode P c (i-1)) .right).or (fromDir P (encode P c (i+1)) .left))
      = if i = (tick P c).pos then some (tick P c).q else none
  rw [incoming,incoming,incoming]
  unfold tick
  cases h : (instr P c.q (c.tape c.pos) (decide (c.pos = 0))).2.2 <;>
    simp [h,shift,show (i-1 = c.pos) ↔ i = c.pos+1 by omega,
      show (i+1 = c.pos) ↔ i = c.pos + (-1) by omega]

theorem simulation (w t : Nat) :
    run (Grid.row (rule P)) (encode P (init P w)) t = encode P (cpu P w t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,one_tick]; rfl

def world (w : Nat) := Grid.seed (rule P) (encode P (init P w))
def light (w : Nat) := Grid.lamp (rule P) (encode P (init P w))

theorem finite_seed (w : Nat) (j x : Int) (out : j ≠ 0 ∨ x < 0 ∨ (w:Int) < x) :
    world P w j x = Grid.empty (rule P) := by
  by_cases hj : j = 0
  · have hx : x ≠ 0 := by omega
    have hu : ¬ (1 ≤ x ∧ x ≤ (w:Int)) := by omega
    simp [world,Grid.seed,Grid.empty,hj,encode,init,hx,rule]
    omega
  · simp [world,Grid.seed,Grid.empty,hj]

theorem timing (w n : Nat) : light P w n = true ↔
    ∃ k, n = 2*k+1 ∧ (cpu P w k).pos = 0 ∧ P.answer (cpu P w k).q = some true := by
  unfold light
  rw [Grid.at_origin]
  have h (c : Config P) : signal P (encode P c 0) = true ↔
      c.pos = 0 ∧ P.answer c.q = some true := by
    by_cases e : c.pos = 0
    · simp [signal,encode,e]
    · simp [signal,encode,Ne.symm e,e]
  simp only [simulation,show (rule P).test = signal P from rfl,h]

def Silent (w : Nat) : Prop := ∀ n, light P w n = false

theorem reach (w : Nat) : (∃ n, light P w n = true) ↔ replies P w true := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨k,_,ht⟩ := (timing P w n).mp h
    exact ⟨k,ht⟩
  · rintro ⟨k,h⟩
    exact ⟨2*k+1,(timing P w _).mpr ⟨k,rfl,h⟩⟩

theorem dark (w : Nat) : Silent P w ↔ ¬ replies P w true := by
  rw [← reach]
  simp [Silent]

theorem stop_dark (w : Nat) (h : replies P w false) : Silent P w :=
  (dark P w).mpr (exclusive P w h)

end Tape


/-! 3. Segunda incompletitud en forma abstracta.

Se separan la derivabilidad (en Lean, "T.pr A") y la fórmula interna
"T.box A". Se piden las condiciones de Hilbert–Bernays–Löb y una sola
instancia del lema diagonal. No se presupone la segunda incompletitud.
No se identifica la verdad en el mundo estándar con una prueba en T.
-/
namespace Logic
open Tape

structure Calculus (F : Type) where
  bot : F
  imp : F → F → F
  box : F → F
  pr : F → Prop
  mp : ∀ {a b}, pr (imp a b) → pr a → pr b
  comp : ∀ {a b c}, pr (imp a b) → pr (imp b c) → pr (imp a c)
  share : ∀ {a b c}, pr (imp a (imp b c)) → pr (imp a b) → pr (imp a c)
  necessitate : ∀ {a}, pr a → pr (box a)
  distribute : ∀ a b, pr (imp (box (imp a b)) (imp (box a) (box b)))
  introspect : ∀ a, pr (imp (box a) (box (box a)))
  diagonal : ∃ g, pr (imp g (imp (box g) bot)) ∧ pr (imp (imp (box g) bot) g)

variable {F : Type} (T : Calculus F)

def Con := T.imp (T.box T.bot) T.bot
def Consistent := ¬ T.pr T.bot

theorem second (hc : Consistent T) : ¬ T.pr (Con T) := by
  intro con
  obtain ⟨g,fwd,rev⟩ := T.diagonal
  have a := T.mp (T.distribute _ _) (T.necessitate fwd)
  have b := T.comp a (T.distribute (T.box g) T.bot)
  have c := T.share b (T.introspect g)
  have d := T.comp c con
  have pg := T.mp rev d
  exact hc (T.mp d (T.necessitate pg))

/-- Tres piezas distintas:
  * el buscador responde sí si y solo si T demuestra una contradicción,
  * T puede demostrar que una prueba de contradicción produciría una señal,
  * la frase "flash" representa fielmente el suceso local.
La última pieza se explicita por semántica externa, no por reflexión en T. -/
structure Bridge (P : Program) (w : Nat) where
  flash : F
  trueAt : F → Prop
  meaning : trueAt flash ↔ ∃ n, light P w n = true
  meaningNot : trueAt (T.imp flash T.bot) ↔ ¬ trueAt flash
  search : replies P w true ↔ T.pr T.bot
  internal : T.pr (T.imp (T.box T.bot) flash)

variable {P : Program} {w : Nat}

theorem detector_iff (b : Bridge T P w) : Silent P w ↔ Consistent T := by
  rw [dark, b.search]
  rfl

/-- La implicación INTERNA es esencial. Una equivalencia comprobada
    únicamente desde fuera de T no autoriza este paso. -/
theorem detector_G2 (b : Bridge T P w) (hc : Consistent T) :
    Silent P w ∧ b.trueAt (T.imp b.flash T.bot) ∧ ¬ T.pr (T.imp b.flash T.bot) := by
  have hs := (detector_iff T b).mpr hc
  refine ⟨hs,b.meaningNot.mpr ?_,?_⟩
  · intro h
    obtain ⟨n,hn⟩ := b.meaning.mp h
    rw [hs n] at hn
    contradiction
  · intro h
    exact second T hc (T.comp b.internal h)

end Logic

/-! 4. Diagonal operacional. Aquí no se supone que T demuestre una reducción
a su propia consistencia. El código de entrada es un número natural.
Para el programa P, la pregunta se refiere al mundo que ejecuta P con
entrada code P. Una máquina que dictamina "silencio" devuelve true en
el origen de la cinta, por lo que, al inspeccionarse, encendería su luz.
-/
namespace Diagonal
open Tape

/-- Ningún programa arbitra correctamente y con respuesta definitiva
    todos los casos de silencio sobre la diagonal. Basta su propio caso. -/
theorem no_total_judge (code : Program → Nat) (judge : Program) :
    ¬ (∀ P, replies judge (code P) true ↔ Silent P (code P)) := by
  intro h
  have eq := (h judge).trans (dark judge (code judge))
  have no : ¬ replies judge (code judge) true := fun yes => eq.mp yes yes
  exact no (eq.mpr no)

/-- Las dos frases a considerar son "silencio" (true) y su negación (false).
    Un certificado es un número. No se exige que toda verdad tenga prueba. -/
abbrev Check := Nat → Bool → Nat → Bool
def Derives (check : Check) (e : Nat) (b : Bool) : Prop :=
  ∃ k, check e b k = true

/-- El buscador físico reúne las dos búsquedas de pruebas. Para cada
    entrada da el dictamen demostrado y solo ese. Por exclusión de respuestas
    esta hipótesis exige consistencia sobre los pares de frases en cuestión.
    No exige terminación si no hay veredicto. -/
def Searches (check : Check) (judge : Program) : Prop :=
  ∀ e b, replies judge e b ↔ Derives check e b

/-- Dos reglas de certificación finita. La primera acepta el testigo de una
    luz encendida. La segunda admite como prueba de silencio una parada
    definitiva con respuesta false en el origen. Su validez semántica se
    demuestra en Tape.stop_dark, que también descarta destellos anteriores. -/
def FiniteEvidence (code : Program → Nat) (check : Check) : Prop :=
  ∀ P : Program,
    (∀ n, light P (code P) n = true → Derives check (code P) false) ∧
    (replies P (code P) false → Derives check (code P) true)

/-- Incompletitud bilateral condicional. La diagonal se obtiene sustituyendo
    el programa buscador por el programa estudiado. No se supone corrección
    semántica general ni independencia previa de ninguna frase. -/
theorem independent (code : Program → Nat) (check : Check) (judge : Program)
    (finds : Searches check judge) (ev : FiniteEvidence code check) :
    Silent judge (code judge) ∧ ¬ Derives check (code judge) true ∧
      ¬ Derives check (code judge) false := by
  let e := code judge
  have noYes : ¬ replies judge e true := by
    intro hy
    obtain ⟨n,hn⟩ := (reach judge e).mpr hy
    have no := (finds e false).mpr ((ev judge).1 n hn)
    exact exclusive judge e no hy
  have nd : ¬ Derives check e true := fun h => noYes ((finds e true).mpr h)
  exact ⟨(dark judge e).mpr noYes, nd, fun h =>
    nd ((ev judge).2 ((finds e false).mpr h))⟩

end Diagonal


/-! 5. Contraste con los mundos finitos de E6.
Para una trayectoria con N estados globales accesibles basta verificar
los instantes 0,...,N-1. Este argumento también vale sin reversibilidad. -/
namespace Finite

theorem cutoff {A : Type} (f : A → A) (s : A) (lamp : A → Bool)
    (states : List A) (bounds : ∀ t, run f s t ∈ states) :
    (∀ n, lamp (run f s n) = false) ↔
      (∀ n, n < states.length → lamp (run f s n) = false) := by
  refine ⟨fun h n _ => h n, ?_⟩
  intro small
  have rep : ∃ i j, i < j ∧ j ≤ states.length ∧ run f s i = run f s j := by
    apply Classical.byContradiction
    intro hn
    have nd : ((List.range (states.length+1)).map (run f s)).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j _ hj hij
      rw [List.getElem_range,List.getElem_range]
      rw [List.length_range] at hj
      exact fun he => hn ⟨i,j,hij,by omega,he⟩
    have h := nd.length_le_of_subset (l₂ := states) (by
      intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact bounds i)
    simp at h
    omega
  obtain ⟨i,j,lt,le,eq⟩ := rep
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < j
    · exact small n (by omega)
    have earlier := ih (i+(n-j)) (by omega)
    rw [run_add,eq,← run_add,show j+(n-j) = n by omega] at earlier
    exact earlier

end Finite

/-! 6. Control positivo y negativo en la MISMA dinámica. El cabezal lee
la casilla 1, vuelve al origen y queda fijo con el valor que ha leído. -/
namespace Control
open Tape

def probe : Program where
  n := 3
  start := 0
  answer q := if q = 2 then some false else if q = 3 then some true else none
  delta q b _ := if q = 0 then (1,b,.right) else (if b then 3 else 2,b,.left)

theorem zero : Silent probe 0 := by
  apply stop_dark
  exact ⟨2,by decide,by decide⟩

theorem one : light probe 1 5 = true ∧ ∀ t < 5, light probe 1 t = false := by
  constructor
  · exact (timing probe 1 5).mpr ⟨2,rfl,by decide,by decide⟩
  · intro t ht
    apply Bool.eq_false_iff.mpr
    intro fire
    obtain ⟨k,hk,_,ans⟩ := (timing probe 1 t).mp fire
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with h | h <;> subst k
    · exact (by decide : probe.answer (cpu probe 1 0).q ≠ some true) ans
    · exact (by decide : probe.answer (cpu probe 1 1).q ≠ some true) ans

-- Comprobación directa en las celdas, además de la prueba por simulación.
theorem direct : light probe 1 5 = true ∧ light probe 0 5 = false := by
  decide +kernel

end Control

/-! 7. El cálculo mismo, sin contar las pistas auxiliares de la red.
Una prueba de bucle especifica dos instantes, configuraciones de cinta
idénticas y ausencia de aceptación hasta el segundo instante. Las cintas
son iguales fuera de la zona visitada porque parten de la misma entrada.
-/
namespace Resource
open Tape Diagonal

def LoopCert (P : Program) (w : Nat) : Prop :=
  ∃ i j, i < j ∧ cpu P w i = cpu P w j ∧
    ∀ t, t < j → ¬ ((cpu P w t).pos = 0 ∧ P.answer (cpu P w t).q = some true)

theorem cert_sound (P : Program) (w : Nat) (loop : LoopCert P w) : Silent P w := by
  obtain ⟨i,j,hij,eq,early⟩ := loop
  apply (dark P w).mpr
  rintro ⟨t,accept⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < j
    · exact early t h accept
    have e : cpu P w (i+(t-j)) = cpu P w t := by
      unfold cpu at *
      rw [run_add,eq,← run_add,show j+(t-j) = t by omega]
    apply ih (i+(t-j)) (by omega)
    rw [e]
    exact accept

/-- Hipótesis adicional: el sistema acepta certificados finitos de bucle
    sin aceptación. Queda excluida la repetición del estado de la cinta,
    incluso si el marcador de la red sigue viajando indefinidamente. -/
theorem no_cpu_repeat (code : Program → Nat) (check : Check) (judge : Program)
    (finds : Searches check judge) (ev : FiniteEvidence code check)
    (loops : ∀ P, LoopCert P (code P) → Derives check (code P) true)
    (i j : Nat) (lt : i < j) : cpu judge (code judge) i ≠ cpu judge (code judge) j := by
  intro eq
  have result := independent code check judge finds ev
  apply result.2.1
  apply loops judge
  refine ⟨i,j,lt,eq,?_⟩
  intro t _ h
  exact (dark judge _).mp result.1 ⟨t,h⟩


-- Enumeración finita de todas las cintas que solo cambian en las casillas xs.
private def tapes (initial : Int → Bool) : List Int → List (Int → Bool)
  | [] => [initial]
  | x :: xs => (tapes initial xs).flatMap fun f =>
      [false,true].map fun b => fun y => if y = x then b else f y

private theorem tapes_mem (initial : Int → Bool) (xs : List Int) (f : Int → Bool)
    (outside : ∀ y, y ∉ xs → f y = initial y) : f ∈ tapes initial xs := by
  induction xs generalizing f with
  | nil =>
    have e : f = initial := funext fun y => outside y (by simp)
    simp [tapes,e]
  | cons x xs ih =>
    let g := fun y => if y = x then initial y else f y
    have hg : g ∈ tapes initial xs := by
      apply ih
      intro y h
      by_cases e : y = x
      · simp [g,e]
      · simp [g,e,outside y (by simp [e,h])]
    rw [tapes]
    refine List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f x,?_,?_⟩⟩
    · cases f x <;> simp
    · funext y
      by_cases e : y = x <;> simp [e,g]

private theorem bounded_configs (P : Program) (w : Nat) (xs : List Int)
    (bounded : ∀ t, (cpu P w t).pos ∈ xs) :
    ∃ cs : List (Config P), ∀ t, cpu P w t ∈ cs := by
  let base := (init P w).tape
  have inv (t : Nat) (y : Int) (h : y ∉ xs) : (cpu P w t).tape y = base y := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ne : y ≠ (cpu P w t).pos := fun e => h (e.symm ▸ bounded t)
      change (tick P (cpu P w t)).tape y = _
      simp [tick,ne,ih]
  refine ⟨xs.flatMap fun i => (List.finRange (P.n+1)).flatMap fun q =>
    (tapes base xs).map fun f => (⟨i,q,f⟩ : Config P), ?_⟩
  intro t
  exact List.mem_flatMap.mpr ⟨_,bounded t,List.mem_flatMap.mpr ⟨_,
    List.mem_finRange (cpu P w t).q,List.mem_map.mpr ⟨_,tapes_mem base xs _ (inv t),rfl⟩⟩⟩

/-- El cabezal del buscador ha de salir de todo conjunto finito de casillas.
    Esto no cuenta bits no nulos, entropía, energía ni coste temporal. -/
theorem unbounded_visits (code : Program → Nat) (check : Check) (judge : Program)
    (finds : Searches check judge) (ev : FiniteEvidence code check)
    (loops : ∀ P, LoopCert P (code P) → Derives check (code P) true)
    (xs : List Int) : ∃ t, (cpu judge (code judge) t).pos ∉ xs := by
  apply Classical.byContradiction
  intro h
  obtain ⟨cs,hcs⟩ := bounded_configs judge (code judge) xs
    (fun t => Classical.byContradiction (fun hn => h ⟨t,hn⟩))
  have nd : ((List.range (cs.length+1)).map (cpu judge (code judge))).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j _ _ lt
    rw [List.getElem_range,List.getElem_range]
    exact no_cpu_repeat code check judge finds ev loops i j lt
  have len := nd.length_le_of_subset (l₂ := cs) (by
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact hcs i)
  simp at len
  omega

end Resource

end E7

#print axioms E7.Grid.local_both
#print axioms E7.Grid.reversible
#print axioms E7.Tape.finite_seed
#print axioms E7.Tape.timing
#print axioms E7.Logic.detector_G2
#print axioms E7.Diagonal.no_total_judge
#print axioms E7.Diagonal.independent
#print axioms E7.Finite.cutoff
#print axioms E7.Control.zero
#print axioms E7.Control.one
#print axioms E7.Control.direct
#print axioms E7.Resource.cert_sound
#print axioms E7.Resource.no_cpu_repeat
#print axioms E7.Resource.unbounded_visits
