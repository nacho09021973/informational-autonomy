/-
Certificación de una ley binaria en un universo reversible finito.
Exploración matemática. Lean 4.37.1. Solo se reutilizan run y run_add de E5.
Dependencia de nacho09021973/informational-autonomy, commit 83ddb9b.
Con ambos archivos en lean/, usando solo Std y E5, se verifica con
  d=$(mktemp -d)
  lean -o "$d/E5.olean" E5.lean && LEAN_PATH="$d" lean -DwarningAsError=true CertReversible.lean

Dos leyes f i permutan el mismo espacio. El estado inicial es común, y
la lectura y la señal son funciones fijas del estado, sin reloj externo.
Se cuenta el espacio completo de estados por ley, no solo el del detector.
Ni la arquitectura ni el significado de la lectura surgen espontáneamente.

Conos causales y memoria. Wait.Causal.silent impide el aviso fiable
en cualquier instante cuyo pasado causal admita todos los patrones.
Wait.Causal.after_delay trata incluso una espera inicial arbitraria
en sistemas finitos reversibles con salida fija. Wait.Shift.reference_iff
contrasta el detector interno con una historia leída desde fuera.
El recuento probabilístico del contraste se da al final como argumento
analítico, independiente de las pruebas de Lean.

Localidad en un anillo clásico. Wait.local_bound y Wait.flag_bound dan
una obstrucción con una salida fija en una ventana de tamaño acotado.
Wait.Shift.block_certificate prueba el resultado positivo con dos leyes
de radio uno, fijas para todos los tamaños, y un aviso de alcance creciente.
El cálculo de la densidad de inicios admisibles figura al final como
argumento analítico aparte. Ningún resultado afirma que el detector surja
espontáneamente ni que los pulsos sean pruebas internas de su preparación.

Ampliación en el espacio de nombres Wait para el primer aviso sin fecha fija.
Se conserva la seguridad de TODOS los pulsos, no solo del primero.
• reserve demuestra que N ≥ M + 2 para M positivo.
• latency da 2M ≤ D (N−M) si todos reciben un aviso en los pasos 1,...,D.
• Ring.attained logra N = M + 2 y D = M cuando 2H ≤ M + 2. Para H fijo
  y M creciente, log₂(N/M) se acerca a cero sin llegar a cero.
  La fórmula usa inicios uniformes. La prueba formal es de cardinalidades.
  No se afirma saturación para cualquier otro régimen de H y D.

permanent_impossible admite cualquier espera. Ni desde un único estado común
se puede garantizar un acierto perpetuo a partir de un pulso en cada ley.

cost y attained tratan otro contrato, con primer pulso en el paso 1.
Cada pulso garantiza H lecturas consecutivas correctas, incluida la actual.
Si se permiten M inicios distintos entre N estados, (H+2) M ≤ N.
Para cada H positivo se alcanza la igualdad con M = 2.
La construcción usa una regla distinta para cada horizonte. No impone
localidad espacial. No se calcula energía ni se reivindica prioridad.

Cómo se cuentan H+2 estados por inicio x. El lector empieza dando un bit b.
En la ley contraria se cuentan los tiempos 1,...,H, en la coincidente H−1
y H. Cada imagen contada lee su ley. Una colisión en tiempos t < u de
la misma ley situaría un inicio en el instante u−t de otra trayectoria.
Por tanto ese inicio ya acierta y t ≥ H−1. La diferencia tiene que ser 1,
imposible porque la señal está apagada al inicio y se enciende al paso 1.
En tiempos iguales basta la inyectividad. Esto prueba la cota sin suponer
que los inicios sean equiprobables.

Interpretación adicional fuera de los teoremas de Lean. Para inicios
uniformes en el subconjunto elegido, log₂(N/M) es el déficit de entropía
en bits respecto a la uniforme total. Puede residir en correlaciones.
Al ejemplo (b,j) se le añade un registro u uniforme módulo H+2 que no
cambia. En vez de j se almacena v = u+j módulo H+2. Se recupera j = v−u
para aplicar la misma regla y las mismas salidas, y se vuelve a codificar.
El cambio de coordenadas es biyectivo. Con b y u independientes uniformes
y v=u al inicio, cada registro es uniforme por separado, pero la fracción
admisible sigue siendo 1/(H+2). La igualdad u=v es preparación física.
-/
import E5
namespace CertReversible
open E5

variable {X : Type}

private theorem count {n : Nat} (e : Fin n → X) (inj : Function.Injective e)
    (all : List X) (covers : ∀ x, x ∈ all) : n ≤ all.length := by
  have nd : ((List.finRange n).map e).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    have same := congrArg Fin.val (inj eq)
    simp only [List.getElem_finRange, Fin.val_cast] at same
    omega
  simpa using nd.length_le_of_subset (show (List.finRange n).map e ⊆ all from
    fun _ _ => covers _)

private theorem cancel {f : X → X} (inj : Function.Injective f) (n : Nat) :
    Function.Injective (fun x => run f x n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (inj h)

/-- Toda órbita finita inyectiva vuelve al origen después de cualquier plazo. -/
private theorem late_return (f : X → X) (inj : Function.Injective f)
    (all : List X) (covers : ∀ x, x ∈ all) (x : X) (t : Nat) :
    ∃ k, run f x (t+k) = x := by
  let e := fun j : Fin (all.length + 1) => run f x j.val
  have coll : ∃ a b : Fin (all.length + 1), a.val < b.val ∧ e a = e b := by
    apply Classical.byContradiction
    intro no
    have le := count e (by
      intro a b eq
      apply Fin.ext
      have ha : ¬ a.val < b.val := fun h => no ⟨a,b,h,eq⟩
      have hb : ¬ b.val < a.val := fun h => no ⟨b,a,h,eq.symm⟩
      omega) all covers
    omega
  obtain ⟨a,b,lt,eq⟩ := coll
  let d := b.val - a.val
  have back : run f x d = x := by
    apply cancel inj a.val
    change run f (run f x d) a.val = run f x a.val
    rw [← run_add, show d+a.val = b.val by unfold d; omega]
    exact eq.symm
  induction t with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+d-1,?_⟩
    rw [show t+1+(k+d-1) = t+k+d by unfold d; omega, run_add, hk, back]

theorem permanent_impossible (f : Bool → X → X) (rev : ∀ i, Function.Injective (f i))
    (all : List X) (covers : ∀ x, x ∈ all) (x : X) (read : X → Bool) :
    ¬ (∀ i, ∃ t, ∀ k, read (run (f i) x (t+k)) = i) := by
  intro eventual
  have h (i : Bool) : read x = i := by
    obtain ⟨t,ht⟩ := eventual i
    obtain ⟨k,hk⟩ := late_return (f i) (rev i) all covers x t
    rw [← hk]
    exact ht k
  exact Bool.false_ne_true ((h false).symm.trans (h true))

structure Test (X : Type) (H : Nat) where
  positive : 0 < H
  step : Bool → X → X
  rev : ∀ i, Function.Injective (step i)
  read : X → Bool
  flag : X → Bool

variable {H : Nat} (D : Test X H)

def Works (x : X) : Prop :=
  D.flag x = false ∧ ∀ i,
    D.flag (D.step i x) = true ∧
    ∀ t, D.flag (run (D.step i) x t) = true →
      ∀ k, k < H → D.read (run (D.step i) x (t+k)) = i

private theorem right (x : X) (hx : Works D x) (i : Bool) (t : Nat)
    (lo : 0 < t) (hi : t ≤ H) : D.read (run (D.step i) x t) = i := by
  have h := (hx.2 i).2 1 (hx.2 i).1 (t-1) (by omega)
  rwa [show 1+(t-1) = t by omega] at h

-- Para cada arranque contamos H imágenes bajo la ley contraria a la
-- lectura inicial y dos bajo la ley coincidente (tiempos H−1 y H).
private def law (x : X) (j : Fin (H+2)) : Bool :=
  if j.val < H then !(D.read x) else D.read x

private def time (j : Fin (H+2)) : Nat :=
  if j.val < H then j.val + 1 else j.val - 1

private def slot (x : X) (j : Fin (H+2)) :=
  run (D.step (law D x j)) x (time j)

private theorem label (x : X) (hx : Works D x) (j : Fin (H+2)) :
    D.read (slot D x j) = law D x j := by
  by_cases z : time j = 0
  · unfold slot
    rw [z, run]
    unfold law
    unfold time at z
    split <;> split at z <;> simp_all <;> omega
  · exact right D x hx _ _ (by omega) (by unfold time; split <;> omega)

private theorem ordered (x y : X) (hx : Works D x) (hy : Works D y)
    (j k : Fin (H+2)) (eq : slot D x j = slot D y k) : time k ≤ time j := by
  have same := (label D x hx j).symm.trans ((congrArg D.read eq).trans (label D y hy k))
  by_cases lt : time j < time k
  · have step : run (D.step (law D x j)) y (time k - time j) = x := by
      apply cancel (D.rev (law D x j)) (time j)
      change run _ (run _ _ _) _ = run _ _ _
      rw [← run_add, Nat.sub_add_cancel (by omega : time j ≤ time k)]
      unfold slot at eq
      rw [← same] at eq
      exact eq.symm
    have hi : time k ≤ H := by unfold time; split <;> omega
    have good := right D y hy (law D x j) (time k - time j) (by omega) (by omega)
    rw [step] at good
    have late : H ≤ j.val := by
      unfold law at good
      split at good
      · cases h : D.read x <;> simp [h] at good
      · omega
    have low : H ≤ time j + 1 := by simp [time,Nat.not_lt.mpr late]; omega
    have one : time k - time j = 1 := by omega
    rw [one,run,run] at step
    have on := (hy.2 (law D x j)).1
    rw [step,hx.1] at on
    contradiction
  · omega

private theorem disjoint (x y : X) (hx : Works D x) (hy : Works D y)
    (j k : Fin (H+2)) (eq : slot D x j = slot D y k) : x = y ∧ j = k := by
  have tm := Nat.le_antisymm (ordered D y x hy hx k j eq.symm) (ordered D x y hx hy j k eq)
  have same := (label D x hx j).symm.trans ((congrArg D.read eq).trans (label D y hy k))
  unfold slot at eq
  rw [← same, ← tm] at eq
  have xy : x = y := cancel (D.rev _) _ eq
  subst y
  refine ⟨rfl,Fin.ext ?_⟩
  unfold law at same
  unfold time at tm
  have pos := D.positive
  by_cases a : j.val < H <;> by_cases b : k.val < H <;>
    simp only [a,b,ite_true,ite_false] at same tm <;>
    first | omega | exact False.elim ((Bool.not_eq_self _).mp same) | exact False.elim ((Bool.not_eq_self _).mp same.symm)

theorem cost {m : Nat} (init : Fin m → X) (inj : Function.Injective init)
    (ok : ∀ a, Works D (init a)) (all : List X) (covers : ∀ x, x ∈ all) :
    m * (H+2) ≤ all.length := by
  let ix := fun a : Fin (m*(H+2)) =>
    (⟨a.val / (H+2), (Nat.div_lt_iff_lt_mul (by omega)).mpr a.isLt⟩ : Fin m)
  let pos := fun a : Fin (m*(H+2)) =>
    (⟨a.val % (H+2),Nat.mod_lt _ (by omega)⟩ : Fin (H+2))
  apply count (fun a => slot D (init (ix a)) (pos a)) _ all covers
  intro a b eq
  obtain ⟨s,t⟩ := disjoint D _ _ (ok (ix a)) (ok (ix b)) (pos a) (pos b) eq
  have u : a.val / (H+2) = b.val / (H+2) := congrArg Fin.val (inj s)
  have v : a.val % (H+2) = b.val % (H+2) := congrArg Fin.val t
  apply Fin.ext
  exact (Nat.div_add_mod a.val (H+2)).symm.trans (by rw [u,v,Nat.div_add_mod])

namespace Example

-- El primer bit b se conserva. Si coincide con la ley, se intercambian
-- 0 y H+1. De lo contrario el contador recorre 0,1,...,H,0,...
abbrev State (H : Nat) := Bool × Fin (H+2)

def tick (H : Nat) (i b : Bool) (j : Fin (H+2)) : Fin (H+2) :=
  if b = i then
    if j.val = 0 then ⟨H+1,by omega⟩ else if j.val = H+1 then 0 else j
  else
    if h : j.val < H then ⟨j.val+1,by omega⟩ else if j.val = H then 0 else j

def next (H : Nat) (i : Bool) (z : State H) : State H :=
  (z.1,tick H i z.1 z.2)

private theorem inject (H : Nat) (i : Bool) : Function.Injective (next H i) := by
  rintro ⟨b,j⟩ ⟨c,k⟩ e
  have bc : b = c := congrArg Prod.fst e
  subst c
  have eq : tick H i b j = tick H i b k := congrArg Prod.snd e
  suffices j = k by rw [this]
  apply Fin.ext
  unfold tick at eq
  split at eq <;> repeat' first | split at eq | (simp only [Fin.ext_iff, Fin.val_zero] at eq; omega)

def device (h : 0 < H) : Test (State H) H where
  positive := h
  step := next H
  rev := inject H
  read z := if z.2.val = 0 ∨ z.2.val = H+1 then z.1 else !z.1
  flag z := decide (z.2.val = 1 ∨ z.2.val = H+1)

private def valid (H : Nat) (i : Bool) (z : State H) : Prop :=
  if z.1 = i then z.2.val = 0 ∨ z.2.val = H+1 else z.2.val ≤ H

private theorem stable (i b : Bool) (t : Nat) :
    valid H i (run (next H i) (b,0) t) := by
  induction t with
  | zero => simp [run,valid]
  | succ t ih =>
    rw [run]
    generalize run (next H i) (b,0) t = z at *
    simp only [valid,next,tick] at *
    split at ih <;> simp_all <;> repeat' first | split | omega
    all_goals simp <;> omega

private theorem goodBit (i b : Bool) (t : Nat) :
    (run (next H i) (b,0) t).1 = b := by
  induction t with
  | zero => rfl
  | succ _ ih => exact ih

private theorem wrongPath (i b : Bool) (ne : b ≠ i) (t : Nat) (le : t ≤ H) :
    (run (next H i) (b,0) t).2.val = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run]
    simp [next,tick,goodBit,ne,ih (by omega),show t < H by omega]

theorem works (h : 0 < H) (b : Bool) : Works (device h) (b,0) := by
  refine ⟨by simp [device],?_⟩
  intro i
  have pulse : (device h).flag (next H i (b,0)) = true := by
    by_cases bi : b = i <;> simp [device,next,tick,bi,h]
  refine ⟨pulse,?_⟩
  intro t on k hk
  change (device h).flag (run (next H i) (b,0) t) = true at on
  change (device h).read (run (next H i) (b,0) (t+k)) = i
  by_cases bi : b = i
  · have st := stable (H:=H) i b (t+k)
    simp only [valid,goodBit,bi,ite_true] at st
    simp only [device,goodBit,bi,st,ite_true]
  · have st := stable (H:=H) i b t
    simp only [valid,goodBit,bi,ite_false] at st
    simp only [device,decide_eq_true_eq] at on
    have eq : run (next H i) (b,0) t = run (next H i) (b,0) 1 := by
      apply Prod.ext
      · rw [goodBit,goodBit]
      · apply Fin.ext
        rw [wrongPath i b bi 1 h]
        omega
    rw [run_add,eq,← run_add]
    have path := wrongPath (H:=H) i b bi (1+k) (by omega)
    simp only [device,goodBit,path,show ¬ (1+k = 0 ∨ 1+k = H+1) by omega]
    exact (Bool.eq_not_of_ne (Ne.symm bi)).symm

def states (H : Nat) : List (State H) :=
  ((List.finRange (H+2)).map (fun j => (false,j))) ++
  ((List.finRange (H+2)).map (fun j => (true,j)))

theorem attained (h : 0 < H) :
    (∀ x, x ∈ states H) ∧ (states H).length = 2 * (H+2) ∧
    Function.Injective (fun b : Bool => ((b,0) : State H)) ∧
    ∀ b, Works (device h) (b,0) := by
  refine ⟨?_,by simp [states,Nat.two_mul],fun _ _ he => congrArg Prod.fst he,works h⟩
  rintro ⟨b,j⟩
  cases b <;> simp [states]

end Example
namespace Wait

def Sound (x : X) : Prop :=
  D.flag x = false ∧ ∀ i t, D.flag (run (D.step i) x t) = true →
    ∀ k, k < H → D.read (run (D.step i) x (t+k)) = i

def Eventually (x : X) : Prop :=
  Sound D x ∧ ∀ i, ∃ t, D.flag (run (D.step i) x t) = true

def By (d : Nat) (x : X) : Prop :=
  Sound D x ∧ ∀ i, ∃ t : Fin d, D.flag (run (D.step i) x (t.val+1)) = true

theorem by_eventual {x : X} {d : Nat} (ok : By D d x) : Eventually D x := by
  refine ⟨ok.1,fun i => ?_⟩
  obtain ⟨t,h⟩ := ok.2 i
  exact ⟨t.val+1,h⟩

theorem step_one (x : X) : By D 1 x ↔ Works D x := by
  constructor
  · intro h
    refine ⟨h.1.1,fun i => ⟨?_,h.1.2 i⟩⟩
    obtain ⟨t,ht⟩ := h.2 i
    have e : t.val = 0 := by omega
    rw [e] at ht
    exact ht
  · intro h
    exact ⟨⟨h.1,fun i => (h.2 i).2⟩,fun i => ⟨0,(h.2 i).1⟩⟩

private theorem pack {Y : Type} {m : Nat} (e : Fin m → Y) (inj : Function.Injective e)
    (xs : List Y) (mem : ∀ a, e a ∈ xs) : m ≤ xs.length := by
  have nd : ((List.finRange m).map e).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    have same := congrArg Fin.val (inj eq)
    simp only [List.getElem_finRange, Fin.val_cast] at same
    omega
  have sub : (List.finRange m).map e ⊆ xs := by
    intro x h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact mem a
  simpa using nd.length_le_of_subset sub

private def lit (all : List X) (i : Bool) :=
  (all.filter D.flag).filter fun z => D.read z == i

private theorem partition {m : Nat} (init : Fin m → X) (inj : Function.Injective init)
    (off : ∀ a, D.flag (init a) = false) (all : List X) (covers : ∀ x, x ∈ all) :
    m + ((lit D all false).length + (lit D all true).length) ≤ all.length := by
  have size := pack init inj (all.filter fun x => !D.flag x)
    (fun a => List.mem_filter.mpr ⟨covers _,by simp [off a]⟩)
  have p := (List.filter_append_perm D.flag all).length_eq
  have q := (List.filter_append_perm D.read (all.filter D.flag)).length_eq
  simp only [List.length_append] at p q
  simp [lit] at q ⊢
  omega

/-- Al menos un estado de aviso por ley, distintos y fuera de los inicios. -/
theorem reserve {m : Nat} (pos : 0 < m) (init : Fin m → X) (inj : Function.Injective init)
    (ok : ∀ a, Eventually D (init a)) (all : List X) (covers : ∀ x, x ∈ all) :
    m + 2 ≤ all.length := by
  have p := partition D init inj (fun a => (ok a).1.1) all covers
  have one (i : Bool) : 0 < (lit D all i).length := by
    let a : Fin m := ⟨0,pos⟩
    obtain ⟨t,on⟩ := (ok a).2 i
    have hit := (ok a).1.2 i t on 0 D.positive
    apply List.length_pos_of_mem (a := run (D.step i) (init a) t)
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨covers _,on⟩,beq_iff_eq.mpr hit⟩
  have p0 := one false
  have p1 := one true
  omega

/-- A tiempo y ley fijos, la reversibilidad permite remontar el aviso
    a un único inicio. Las d fechas no son un reloj en la máquina. -/
theorem latency {m d : Nat} (init : Fin m → X) (inj : Function.Injective init)
    (ok : ∀ a, By D d (init a)) (all : List X) (covers : ∀ x, x ∈ all) :
    2*m ≤ d*(all.length-m) := by
  have p := partition D init inj (fun a => (ok a).1.1) all covers
  have bound (i : Bool) : m ≤ d*(lit D all i).length := by
    let t := fun a => Classical.choose ((ok a).2 i)
    let e := fun a => (t a, run (D.step i) (init a) ((t a).val+1))
    have ei : Function.Injective e := by
      intro a b eq
      have et : t a = t b := congrArg Prod.fst eq
      have es : run (D.step i) (init a) ((t a).val+1) =
          run (D.step i) (init b) ((t b).val+1) := congrArg Prod.snd eq
      rw [et] at es
      exact inj (cancel (D.rev i) _ es)
    let pairs := fun l : List X => l.flatMap (fun x => (List.finRange d).map (fun r => (r,x)))
    have len (l : List X) : (pairs l).length = d*l.length := by
      induction l with
      | nil => simp [pairs]
      | cons x l ih =>
        unfold pairs at *
        rw [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
            ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rw [← len]
    apply pack e ei
    intro a
    have on : D.flag (e a).2 = true := Classical.choose_spec ((ok a).2 i)
    have hit := (ok a).1.2 i ((t a).val+1) on 0 D.positive
    exact List.mem_flatMap.mpr ⟨(e a).2,
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨covers _,on⟩,beq_iff_eq.mpr hit⟩,
      List.mem_map.mpr ⟨t a,List.mem_finRange _,rfl⟩⟩
  rw [Nat.two_mul]
  exact Nat.le_trans (Nat.add_le_add (bound false) (bound true))
    (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left d (by omega))
namespace Ring
variable {m : Nat}
abbrev Space (m : Nat) := Fin (m+2)

def start (a : Fin m) : Space m := ⟨a.val+1,by omega⟩

-- Cada ley recorre su ciclo en orden ascendente en su propia coordenada.
-- El extremo opuesto queda fijo y es inaccesible desde los inicios.
def coord (i : Bool) (x : Space m) : Space m :=
  if i then ⟨m+1-x.val,by omega⟩ else x

private theorem twice (i : Bool) (x : Space m) : coord i (coord i x) = x := by
  cases i
  · rfl
  · apply Fin.ext
    change m+1-(m+1-x.val) = x.val
    omega

def turn (x : Space m) : Space m :=
  if h : x.val < m then ⟨x.val+1,by omega⟩ else if x.val = m then 0 else x

def move (i : Bool) (x : Space m) := coord i (turn (coord i x))

private theorem inject (i : Bool) : Function.Injective (move (m:=m) i) := by
  have ci : Function.Injective (coord (m:=m) i) :=
    Function.LeftInverse.injective (twice i)
  intro x y he
  apply ci
  have ht := ci he
  change turn (coord i x) = turn (coord i y) at ht
  apply Fin.ext
  unfold turn at ht
  repeat' first | split at ht | (simp only [Fin.ext_iff,Fin.val_zero] at ht; omega)

def machine (m : Nat) (h : 0 < H) : Test (Space m) H where
  positive := h
  step := move
  rev := inject
  read x := decide (H ≤ x.val)
  flag x := decide (x.val = 0 ∨ x.val = m+1)

private theorem active (i : Bool) (a : Fin m) :
    1 ≤ (coord i (start a)).val ∧ (coord i (start a)).val ≤ m := by
  cases i <;> simp [coord,start] <;> omega

private theorem next (i : Bool) (x : Space m) (t : Nat) :
    coord i (run (move i) x (t+1)) = turn (coord i (run (move i) x t)) := by
  rw [run,move,twice]

private theorem inside (i : Bool) (a : Fin m) (t : Nat) :
    (coord i (run (move i) (start a) t)).val ≤ m := by
  induction t with
  | zero => exact (active i a).2
  | succ t ih =>
    rw [next]
    unfold turn
    split
    · simp; omega
    · split
      · exact Nat.zero_le _
      · omega

private theorem forward (i : Bool) (x : Space m) (k : Nat)
    (room : (coord i x).val + k ≤ m) :
    (coord i (run (move i) x k)).val = (coord i x).val + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [next]
    have prev := ih (by omega)
    have lt : (coord i (run (move i) x k)).val < m := by omega
    unfold turn
    rw [dite_eq_left lt]
    simp [prev,Nat.add_assoc]

private theorem flag_iff (h : 0 < H) (i : Bool) (x : Space m)
    (valid : (coord i x).val ≤ m) :
    (machine m h).flag x = true ↔ (coord i x).val = 0 := by
  change decide (x.val = 0 ∨ x.val = m+1) = true ↔ _
  rw [decide_eq_true_eq]
  cases i
  · change x.val ≤ m at valid
    change _ ↔ x.val = 0
    omega
  · change m+1-x.val ≤ m at valid
    change _ ↔ m+1-x.val = 0
    omega

/-- El primer aviso ocurre en m+1-x para la ley 0 y en x para la ley 1. -/
theorem first (h : 0 < H) (a : Fin m) (i : Bool) :
    let d := m - (coord i (start a)).val
    d < m ∧ (machine m h).flag (run (move i) (start a) (d+1)) = true ∧
    ∀ t, t ≤ d → (machine m h).flag (run (move i) (start a) t) = false := by
  have ha := active i a
  let d := m - (coord i (start a)).val
  have eq : (coord i (run (move i) (start a) d)).val = m := by
    rw [forward i _ d (by unfold d; omega)]
    unfold d
    omega
  refine ⟨by omega,?_,?_⟩
  · rw [flag_iff h i _ (inside i a _),next]
    change (turn (coord i (run (move i) (start a) d))).val = 0
    simp [turn,eq]
  · intro t ht
    apply Bool.eq_false_iff.mpr
    intro on
    have e := (flag_iff h i _ (inside i a t)).mp on
    rw [forward i _ t (by omega)] at e
    omega

theorem works (h : 0 < H) (size : 2*H ≤ m+2) (a : Fin m) :
    By (machine m h) m (start a) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (first h a false).2.2 0 (Nat.zero_le _)
  · intro i t on k hk
    have zero := (flag_iff h i _ (inside i a t)).mp on
    have room : (coord i (run (move i) (start a) t)).val + k ≤ m := by
      have := a.isLt
      omega
    have pos := forward i _ k room
    rw [zero,Nat.zero_add,← run_add] at pos
    change decide (H ≤ (run (move i) (start a) (t+k)).val) = i
    cases i
    · change (run (move false) (start a) (t+k)).val = k at pos
      simp [pos,Nat.not_le.mpr hk]
    · change m+1-(run (move true) (start a) (t+k)).val = k at pos
      exact decide_eq_true (by omega)
  · intro i
    exact ⟨⟨_,(first h a i).1⟩,(first h a i).2.1⟩

/-- En este régimen se saturan a la vez las cotas de espacio y de espera. -/
theorem attained (_pos : 0 < m) (h : 0 < H) (size : 2*H ≤ m+2) :
    Function.Injective (start (m:=m)) ∧
    (∀ a : Fin m, By (machine m h) m (start a)) ∧
    ∀ d, (∀ a : Fin m, By (machine m h) d (start a)) → m ≤ d := by
  have inj : Function.Injective (start (m:=m)) := by
    intro a b eq
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val eq))
  refine ⟨inj,works h size,?_⟩
  intro d ok
  have le := latency _ _ inj ok (List.finRange (m+2)) List.mem_finRange
  rw [List.length_finRange, Nat.add_sub_cancel_left] at le
  omega

end Ring

/- Un detector local ve una proyección V del microestado. Cada patrón local
   observado tiene al menos b extensiones globales que conservan las salidas.
   En un anillo completo de L celdas de q símbolos con r celdas visibles,
   b = q^(L-r) y N = q^L. Entonces M/N ≤ 1 − 2/q^r. No se restringe la espera.
   No hace falta que la evolución sea local para esta obstrucción. -/
theorem local_bound {m b : Nat} {V : Type} (view : X → V)
    (same : ∀ x y, view x = view y → D.flag x = D.flag y ∧ D.read x = D.read y)
    (many : ∀ x, ∃ e : Fin b → X, Function.Injective e ∧ ∀ j, view (e j) = view x)
    (pos : 0 < m) (init : Fin m → X) (inj : Function.Injective init)
    (ok : ∀ a, Eventually D (init a)) (all : List X) (covers : ∀ x, x ∈ all) :
    m + 2*b ≤ all.length := by
  have p := partition D init inj (fun a => (ok a).1.1) all covers
  have countLit (i : Bool) : b ≤ (lit D all i).length := by
    let a : Fin m := ⟨0,pos⟩
    obtain ⟨t,on⟩ := (ok a).2 i
    have right := (ok a).1.2 i t on 0 D.positive
    let x := run (D.step i) (init a) t
    obtain ⟨e,he,hv⟩ := many x
    apply pack e he
    intro j
    obtain ⟨hf,hr⟩ := same _ _ (hv j)
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨covers _,hf.trans on⟩,
      beq_iff_eq.mpr (hr.trans right)⟩
  have p0 := countLit false
  have p1 := countLit true
  omega

/-- Si solo el aviso es local, basta excluir un patrón completo.
    La lectura de la ley puede incluso consultar toda la configuración. -/
theorem flag_bound {m b : Nat} {V : Type} (view : X → V)
    (same : ∀ x y, view x = view y → D.flag x = D.flag y)
    (many : ∀ x, ∃ e : Fin b → X, Function.Injective e ∧ ∀ j, view (e j) = view x)
    (pos : 0 < m) (init : Fin m → X) (inj : Function.Injective init)
    (ok : ∀ a, Eventually D (init a)) (all : List X) (covers : ∀ x, x ∈ all) :
    m + b ≤ all.length := by
  let a : Fin m := ⟨0,pos⟩
  obtain ⟨t,on⟩ := (ok a).2 false
  let x := run (D.step false) (init a) t
  obtain ⟨e,he,hv⟩ := many x
  have litSize := pack e he (all.filter D.flag)
    (fun j => List.mem_filter.mpr ⟨covers _,(same _ _ (hv j)).trans on⟩)
  have darkSize := pack init inj (all.filter fun z => !D.flag z)
    (fun j => List.mem_filter.mpr ⟨covers _,by simp [(ok j).1.1]⟩)
  have p := (List.filter_append_perm D.flag all).length_eq
  rw [List.length_append] at p
  omega

namespace Shift

/- Dos leyes fijas en anillos de longitud n+1 con dos bits por sitio.
   La pista i lee su vecina derecha y la otra se queda quieta. La inversa
   lee la vecina izquierda. El bit estimado es el XOR de la celda 0.
   La señal usa H celdas y NO es un instrumento de tamaño fijo. -/

variable {n : Nat}
abbrev Site (n : Nat) := Fin (n+1)
abbrev World (n : Nat) := Bool → Site n → Bool

def succ (p : Site n) : Site n := p+1
def pred (p : Site n) : Site n :=
  if p.val = 0 then Fin.last n else ⟨p.val-1,by omega⟩

private theorem next_prev (p : Site n) : succ (pred p) = p := by
  unfold succ pred
  split
  · rw [Fin.last_add_one]
    apply Fin.ext
    simp_all
  · apply Fin.ext
    rw [Fin.val_add_one]
    split
    · rename_i h
      have hh := congrArg Fin.val h
      simp only [Fin.val_last] at hh
      omega
    · simp
      omega

private theorem prev_next (p : Site n) : pred (succ p) = p := by
  unfold pred succ
  simp only [Fin.val_add_one]
  by_cases h : p = Fin.last n
  · subst p; simp
  · simp [h]

def advance (i : Bool) (x : World n) : World n :=
  fun j p => x j (if j = i then succ p else p)

def back (i : Bool) (x : World n) : World n :=
  fun j p => x j (if j = i then pred p else p)

theorem reversible (i : Bool) (x : World n) :
    back i (advance i x) = x ∧ advance i (back i x) = x := by
  constructor <;> funext j p <;> by_cases hj : j = i <;>
    simp [back,advance,hj,next_prev,prev_next]

def site (n k : Nat) : Site n := run succ 0 k

private theorem moving (i : Bool) (x : World n) (p : Site n) (t : Nat) :
    run (advance i) x t i p = x i (run succ p t) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [run,advance,ite_eq_left (rfl : i = i),ih]
    have eq := run_add succ p 1 t
    rw [Nat.add_comm 1 t] at eq
    rw [eq]
    rfl

private theorem still (i : Bool) (x : World n) (p : Site n) (t : Nat) :
    run (advance i) x t (!i) p = x (!i) p := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,advance]; simpa using ih

def mark (H : Nat) (i : Bool) (x : World n) : Prop :=
  ∀ k : Fin H, (x i (site n k.val) ^^ x (!i) 0) = i

private instance (i : Bool) (x : World n) : Decidable (mark H i x) := by
  unfold mark; infer_instance

def device (n : Nat) (h : 0 < H) : Test (World n) H where
  positive := h
  step := advance
  rev i := Function.LeftInverse.injective (fun x => (reversible i x).1)
  read x := x false 0 ^^ x true 0
  flag x := decide (∃ i : Bool, mark H i x)

/-- Se descartan bloques constantes en el origen y se exige un bloque
    futuro apropiado por pista. La preparación es común a las dos leyes. -/
def Ready (H : Nat) (x : World n) : Prop :=
  ∀ i : Bool,
    (∃ a b : Fin H, x i (site n a.val) ≠ x i (site n b.val)) ∧
    ∃ t : Fin (n+1), ∀ k : Fin H, (x i (site n (t.val+k.val)) ^^ x (!i) 0) = i

private theorem no_mark {x : World n} (i : Bool)
    (varies : ∃ a b : Fin H, x i (site n a.val) ≠ x i (site n b.val)) :
    ¬mark H i x := by
  obtain ⟨a,b,diff⟩ := varies
  intro hit
  have eq := (hit a).trans (hit b).symm
  apply diff
  cases h : x (!i) 0 <;> simpa [h] using eq

private theorem future (i : Bool) (x : World n) (t k : Nat) :
    run (advance i) x t i (site n k) = x i (site n (t+k)) := by
  rw [moving,site,site, Nat.add_comm t k,run_add]

theorem certifies (h : 0 < H) (x : World n) (ok : Ready H x) :
    Eventually (device n h) x := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply decide_eq_false
    rintro ⟨i,hit⟩
    exact no_mark i (ok i).1 hit
  · intro i t on k hk
    change decide (∃ j, mark H j (run (advance i) x t)) = true at on
    obtain ⟨j,hit⟩ := of_decide_eq_true on
    have ji : j = i := by
      by_cases ji : j = i
      · exact ji
      · have opp := Bool.eq_not_of_ne ji
        subst j
        exfalso
        apply no_mark (!i) _ hit
        obtain ⟨a,b,ne⟩ := (ok (!i)).1
        exact ⟨a,b,by rw [still,still]; exact ne⟩
    subst j
    have good := hit ⟨k,hk⟩
    rw [future,still] at good
    have eq : (device n h).read (run (advance i) x (t+k)) =
        (run (advance i) x (t+k) i 0 ^^ run (advance i) x (t+k) (!i) 0) := by
      cases i
      · rfl
      · exact Bool.xor_comm _ _
    change (device n h).read (run (advance i) x (t+k)) = i
    rw [eq,moving,still]
    exact good
  · intro i
    obtain ⟨t,block⟩ := (ok i).2
    refine ⟨t.val,?_⟩
    apply decide_eq_true
    refine ⟨i,?_⟩
    intro k
    change (run (advance i) x t.val i (site n k.val) ^^ run (advance i) x t.val (!i) 0) = i
    rw [future,still]
    exact block k

/-- Subconjunto de Ready cuyo tamaño se calcula por bloques independientes.
    Solo se comprueba la preparación en bloques disjuntos. El aviso opera
    en cada instante, también fuera de los límites de los bloques. -/
def Blocks (H K : Nat) (x : World n) : Prop :=
  ∀ i : Bool,
    (∃ a b : Fin H, x i (site n a.val) ≠ x i (site n b.val)) ∧
    ∃ j : Fin K, ∀ k : Fin H,
      (x i (site n ((j.val+1)*H+k.val)) ^^ x (!i) 0) = i

theorem block_certificate (h : 0 < H) (K : Nat) (fits : (K+1)*H ≤ n+1)
    (x : World n) (ok : Blocks H K x) : By (device n h) (K*H) x := by
  have ready : Ready H x := by
    intro i
    refine ⟨(ok i).1,?_⟩
    obtain ⟨j,hj⟩ := (ok i).2
    have le : (j.val+1)*H ≤ K*H := Nat.mul_le_mul_right H j.isLt
    rw [Nat.succ_mul] at fits
    exact ⟨⟨(j.val+1)*H,by omega⟩,hj⟩
  refine ⟨(certifies h x ready).1,fun i => ?_⟩
  obtain ⟨j,hj⟩ := (ok i).2
  have le : (j.val+1)*H ≤ K*H := Nat.mul_le_mul_right H j.isLt
  have pos : 0 < (j.val+1)*H := Nat.mul_pos (Nat.succ_pos j.val) h
  let t : Fin (K*H) := ⟨(j.val+1)*H-1,by omega⟩
  refine ⟨t,?_⟩
  change decide (∃ l, mark H l (run (advance i) x (t.val+1))) = true
  rw [show t.val+1 = (j.val+1)*H from Nat.sub_add_cancel pos]
  apply decide_eq_true
  refine ⟨i,?_⟩
  intro k
  rw [future,still]
  exact hj k

/- Recuento analítico complementario (fuera de Lean).
   Para H ≥ 2, K ≥ 1 y L ≥ (K+1)H, con las 4^L configuraciones equiprobables,
   la fracción exacta definida por Blocks es
     p = (1-2^(1-H))² (1-(1-2^(-H))^K)².
   Los dos primeros bloques deben ser no constantes. Condicionados esos bloques,
   cada pista busca una palabra constante determinada por el primer bit de la
   pista opuesta. Cada uno de sus K bloques disjuntos la tiene con probabilidad
   2^(-H). Las pistas y los bloques restantes son entonces independientes.
   Con K = H·2^H, (1-2^(-H))^K ≤ exp(-H). Se sigue p → 1 y −log₂(p) → 0.
   No hay intervención temporal. Todas las traslaciones de los bloques
   cuentan para la seguridad, incluidas las que atraviesan la unión del anillo.
   El precio es una condición de aviso de alcance H y una espera de hasta KH.
   La arquitectura es la misma para todas las longitudes. Como en la pregunta
   binaria original, las dos leyes candidatas se distinguen por qué pista se
   desplaza. No se guarda ese selector como un bit preparado en el anillo. -/

/-- Datos de las dos pistas recibidos en la celda cero después de t pasos. -/
def sample (i : Bool) (x : World n) (t : Nat) (j : Bool) : Bool :=
  run (advance i) x t j 0

/-- El cono de la muestra móvil se reduce a una única celda a distancia t
    (coordenada módulo la longitud del anillo). -/
theorem sample_path (i : Bool) (x : World n) (t : Nat) :
    sample i x t i = x i (site n t) ∧ sample i x t (!i) = x (!i) 0 :=
  ⟨moving i x 0 t,still i x 0 t⟩

/-- Contraste externo con la muestra inicial. En los arranques Ready se
    identifica exactamente la ley j por el cambio de la pista j antes de H.
    No se concede esa referencia a un observador sin preparar. -/
theorem reference_iff (i : Bool) (x : World n) (ok : Ready H x) (j : Bool) :
    (∃ t : Fin H, sample i x t.val j ≠ sample i x 0 j) ↔ j = i := by
  constructor
  · rintro ⟨t,changed⟩
    apply Classical.byContradiction
    intro ne
    rw [Bool.eq_not_of_ne ne,(sample_path i x t.val).2,(sample_path i x 0).2] at changed
    exact changed rfl
  · rintro rfl
    obtain ⟨a,b,diff⟩ := (ok j).1
    by_cases h : sample j x a.val j = sample j x 0 j
    · refine ⟨b,fun e => diff ?_⟩
      rw [← (sample_path j x a.val).1,← (sample_path j x b.val).1,h,e]
    · exact ⟨a,h⟩

end Shift

namespace Causal

/-- Alcanzabilidad a plazo fijo por reversibilidad en un espacio finito. -/
private theorem onto (all : List X) (covers : ∀ x, x ∈ all)
    (i : Bool) (t : Nat) (z : X) : ∃ y, run (D.step i) y t = z := by
  obtain ⟨k,h⟩ := late_return (D.step i) (D.rev i) all covers z t
  rw [Nat.add_comm t k,run_add] at h
  exact ⟨_,h⟩

/-- La información accesible al final factoriza a través del pasado causal.
    Se supone que cada patrón del pasado de la ley rival se puede completar
    con algún inicio permitido. Entonces esa ley puede reproducir la vista
    del detector en el instante t, aunque el estado global rival sea distinto. -/
theorem reproduce {V P : Type} (all : List X) (covers : ∀ x, x ∈ all)
    (i : Bool) (t : Nat) (view : X → V) (past : X → P)
    (cone : ∀ a b, past a = past b →
      view (run (D.step i) a t) = view (run (D.step i) b t))
    (allowed : X → Prop)
    (full : ∀ y, ∃ a, allowed a ∧ past a = past y) (z : X) :
    ∃ a, allowed a ∧ view (run (D.step i) a t) = view z := by
  obtain ⟨y,hy⟩ := onto D all covers i t z
  obtain ⟨a,ha,eq⟩ := full y
  exact ⟨a,ha,(cone a y eq).trans (congrArg view hy)⟩

/-- Basta exigir ausencia de errores en UN instante, incluso después de
    una espera. Si ambos pasados tienen soporte completo, en ese instante
    toda señal segura es muda en cualquier microestado. -/
theorem silent {V P : Type} (all : List X) (covers : ∀ x, x ∈ all)
    (t : Nat) (view : X → V) (past : Bool → X → P)
    (localOut : ∀ a b, view a = view b → D.flag a = D.flag b ∧ D.read a = D.read b)
    (cone : ∀ i a b, past i a = past i b →
      view (run (D.step i) a t) = view (run (D.step i) b t))
    (allowed : X → Prop)
    (full : ∀ i y, ∃ a, allowed a ∧ past i a = past i y)
    (safe : ∀ i a, allowed a → D.flag (run (D.step i) a t) = true →
      D.read (run (D.step i) a t) = i) (z : X) : D.flag z = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  let i := !(D.read z)
  obtain ⟨a,ha,eq⟩ := reproduce D all covers i t view (past i) (cone i) allowed (full i) z
  obtain ⟨ef,er⟩ := localOut _ _ eq
  have contra := (safe i a ha (ef.trans on)).symm.trans er
  exact (Bool.not_eq_self _).mp contra

/-- Ni siquiera descartar todo un transitorio resuelve la ambigüedad.
    Para las leyes finitas reversibles basta que la vista instantánea tenga
    soporte inicial completo. Cada posible falso aviso vuelve a presentarse. -/
theorem after_delay {V : Type} (all : List X) (covers : ∀ x, x ∈ all)
    (view : X → V)
    (localOut : ∀ a b, view a = view b → D.flag a = D.flag b ∧ D.read a = D.read b)
    (allowed : X → Prop) (full : ∀ z, ∃ a, allowed a ∧ view a = view z)
    (safe : ∀ i a, allowed a → ∃ T, ∀ k,
      D.flag (run (D.step i) a (T+k)) = true → D.read (run (D.step i) a (T+k)) = i)
    (z : X) : D.flag z = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  let i := !(D.read z)
  obtain ⟨a,ha,eq⟩ := full z
  obtain ⟨T,ht⟩ := safe i a ha
  obtain ⟨k,hk⟩ := late_return (D.step i) (D.rev i) all covers a T
  obtain ⟨ef,er⟩ := localOut _ _ ((congrArg view hk).trans eq)
  exact (Bool.not_eq_self _).mp ((ht k (ef.trans on)).symm.trans er)

/- Aplicación clásica y controles. Argumentos complementarios fuera de Lean.

En un anillo con vecindad S, dos inicios que coinciden en la suma de la
zona visible con t copias de S dan la misma vista al paso t, por inducción.
Es la hipótesis cone. Se puede usar la unión de los conos de ambas leyes.
Si los patrones de ese pasado tienen soporte completo, reproduce construye
un inicio admisible rival para cualquier salida local. Soporte completo
no exige probabilidades iguales. Para imponer seguridad basta excluir
un aviso falso, incluso de probabilidad muy pequeña.

En Blocks de Shift, si H ≥ 2, K ≥ 1 y r < min(H,K), toda asignación
en r celdas admite una extensión. Se completan las dos pistas del primer
bloque para que varíen y se escoge un bloque posterior sin celdas fijadas.
En él se escriben los dos objetivos correspondientes a los bits del origen.
La memoria adicional puede arrancar arbitrariamente si no hay restricciones
conjuntas con los datos. Así se aplica after_delay a cualquier salida fija
sobre esas celdas, con toda la dinámica de la memoria incluida en el espacio
finito reversible. No se presupone que baste con marginales uniformes.

Por contraste, un auditor con dos bits fiables de referencia detecta un
cambio de la pista móvil en ≤ H−1 pasos en Ready. Es una identificación
externa de la ley, no una realización de la señal prospectiva de H pasos.
Para observar solo el origen este plazo es óptimo en Blocks con H ≥ 2:
en ambas pistas se puede poner H−1 ceros seguidos de un uno y completar
el segundo bloque con los dos objetivos. Ambas leyes dan el mismo prefijo
hasta H−2. Sin la restricción Blocks, partiendo de todos los bits uniformes
independientes y leyes equiprobables, las dos historias solo se solapan si
no hay cambio. Para T menor que la longitud del anillo esto ocurre con
probabilidad 2^(−T) en ambas leyes. El error óptimo al decidir desde la
historia 0,...,T es 2^(−T−1), frente a 1/2 desde una instantánea uniforme.
La historia externa incluye un inicio definido. No es memoria gratuita.

Métodos que motivan la separación de canales:
nacho09021973/qca-causal-cones, 214ac23, theory/CAUSAL_BODY_GEOMETRY.md §1.
nacho09021973/nachocausal, b065598, research_program/synthesis/op12_tv_zero_3p1.md §2
y dev/PR003_INFO_BOUND_NOTES.md §0. Se usa el razonamiento sobre soporte
y canales observables. No se trasladan resultados cuánticos o gravitatorios.
-/
end Causal

end Wait

end CertReversible

#print axioms CertReversible.permanent_impossible
#print axioms CertReversible.cost
#print axioms CertReversible.Example.attained


#print axioms CertReversible.Wait.step_one
#print axioms CertReversible.Wait.reserve
#print axioms CertReversible.Wait.latency
#print axioms CertReversible.Wait.Ring.first
#print axioms CertReversible.Wait.Ring.attained

#print axioms CertReversible.Wait.local_bound
#print axioms CertReversible.Wait.Shift.certifies
#print axioms CertReversible.Wait.flag_bound
#print axioms CertReversible.Wait.Shift.reversible
#print axioms CertReversible.Wait.Shift.block_certificate

#print axioms CertReversible.Wait.Shift.sample_path
#print axioms CertReversible.Wait.Shift.reference_iff
#print axioms CertReversible.Wait.Causal.reproduce
#print axioms CertReversible.Wait.Causal.silent
#print axioms CertReversible.Wait.Causal.after_delay

