import E6

namespace E6.GeneralImpossibility
open E5 E5.Four E6 E6.Four

abbrev Joint := (P × Mem) × Bool
abbrev Input := (Mem × Bool) × Bool

def signalNext (q : Bool) (p : Mem × Bool) : Bool :=
  if !q then
    (p.1 == 1) || (p.1 == 4 && !p.2)
  else
    !(p.1 == 4 || (p.1 == 1 && !p.2))

def observe (z : Joint) : Input := (view (worlds false) z.1, z.2)

def advanceJoint (i : Bool) (z : Joint) : Joint :=
  let p := view (worlds i) z.1
  (advance (worlds i) five z.1, signalNext z.2 p)

structure Monitor (M : Type) where
  next : M → Input → M
  emit : M → Input → Bool

def advanceMonitor {M : Type} (mon : Monitor M) (i : Bool) (z : Joint × M) : Joint × M :=
  (advanceJoint i z.1, mon.next z.2 (observe z.1))

def monRun {M : Type} (mon : Monitor M) (i : Bool) (x : P) (s : Mem)
    (q : Bool) (m : M) := run (advanceMonitor mon i) (((x,s),q),m)

def emits {M : Type} (mon : Monitor M) (i : Bool) (x : P) (s : Mem)
    (q : Bool) (m : M) (t : Nat) : Bool :=
  let z := monRun mon i x s q m t
  mon.emit z.2 (observe z.1)

def Safe {M : Type} (mon : Monitor M) : Prop :=
  ∀ (i : Bool) (x : P) (s : Mem) (m : M) (t : Nat),
    emits mon i x s true m t = false

def Live {M : Type} (mon : Monitor M) : Prop :=
  ∀ (i : Bool) (x : P) (s : Mem) (m : M),
    ∃ t, emits mon i x s false m t = true

theorem shift :
    advanceJoint false (((2 : P),(4 : Mem)),true) = (((3 : P),(1 : Mem)),false) := by
  decide

theorem suffix (M : Type) (mon : Monitor M) (m : M) (t : Nat) :
    monRun mon false 2 4 true m (t+1) =
    monRun mon false 3 1 false
      (mon.next m (observe (((2 : P),(4 : Mem)),true))) t := by
  induction t with
  | zero =>
    change advanceMonitor mon false ((((2 : P),(4 : Mem)),true),m) = _
    simp [advanceMonitor, monRun, run, shift]
  | succ t ih =>
    change advanceMonitor mon false (monRun mon false 2 4 true m (t+1)) =
      advanceMonitor mon false (monRun mon false 3 1 false
        (mon.next m (observe (((2 : P),(4 : Mem)),true))) t)
    rw [ih]

theorem impossible (M : Type) (m₀ : M) (mon : Monitor M) :
    ¬ (Safe mon ∧ Live mon) := by
  intro ⟨hs, hl⟩
  obtain ⟨t, ht⟩ := hl false 3 1 (mon.next m₀ (observe (((2 : P),(4 : Mem)),true)))
  have hu := hs false 2 4 m₀ (t+1)
  unfold emits at ht hu
  rw [suffix] at hu
  rw [ht] at hu
  contradiction

#print axioms impossible
end E6.GeneralImpossibility

-- Tabla exacta usada en el experimento anterior.
namespace E6.GeneralImpossibility
open E6.Four

def reference : Bool → Mem → Bool → Bool := fun q m b =>
  match q, m.val, b with
  | false, 1, _ => true
  | false, 4, false => true
  | false, _, _ => false
  | true, 1, false => false
  | true, 4, _ => false
  | true, _, _ => true

theorem signal_matches : ∀ (q : Bool) (m : Mem) (b : Bool),
    signalNext q (m,b) = reference q m b := by decide
end E6.GeneralImpossibility
