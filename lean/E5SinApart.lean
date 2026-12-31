/-
Contraejemplo a la lectura amplia de E5 (informational-autonomy, commit af1a4dd).

QUÉ PRUEBA. Con cero memoria auxiliar (B = Unit) hay un controlador determinista
que, desde toda posición y todo código inicial, se sincroniza con C4 y con K4 y
visita perpetuamente todas sus posiciones.

QUÉ NO PRUEBA. No contradice ningún teorema de E5: aquí ambos mundos usan el mismo
código de posición, así que falla la hipótesis `Apart` (teorema `no_apart`).
El controlador no distingue en qué mundo está.

COMPROBACIÓN. Desde la carpeta `lean/`:

  mkdir -p /tmp/e5check
  lean -o /tmp/e5check/E5.olean E5.lean
  LEAN_PATH=/tmp/e5check lean E5SinApart.lean

No debe dar errores; las tres últimas líneas muestran los axiomas usados.
-/
import E5
open E5 E5.Four

namespace E5SinApart

/-- Si la lectura coincide con la esperada en `q`, avanza; si no, 0→0, 1→3, 2→2, 3→1. -/
def f0 (q : P) (o : Bool) : P :=
  if y q = o then a q else match q.val with
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | _ => 1

/-- Pulsa siempre A (`false`). La memoria auxiliar es `Unit`: cero bits. -/
def D0 : Agent P Unit Bool Bool := ⟨fun _ _ => false, fun s o => (f0 s.1 o, ())⟩

/-- Alineado a los dos pasos desde los 16 inicios, en ambos mundos. -/
theorem alineado : ∀ x q : P,
    (run (step C D0) (x,q,()) 2).2.1 = (run (step C D0) (x,q,()) 2).1 ∧
    (run (step K D0) (x,q,()) 2).2.1 = (run (step K D0) (x,q,()) 2).1 := by
  decide +kernel

/-- Cuatro instantes consecutivos cubren las cuatro posiciones. -/
theorem recorre : ∀ x q z : P,
    (∃ n : Fin 4, (run (step C D0) (x,q,()) n.val).1 = z) ∧
    (∃ n : Fin 4, (run (step K D0) (x,q,()) n.val).1 = z) := by
  decide +kernel

theorem invC : Inv C D0 id := by
  rintro ⟨x,q,b⟩ h; change q = x at h; subst q
  exact (by decide : ∀ x : P, f0 x (y x) = a x) x

theorem invK : Inv K D0 id := by
  rintro ⟨x,q,b⟩ h; change q = x at h; subst q
  exact (by decide : ∀ x : P, f0 x (y x) = a x) x

theorem cubre (W : World P Bool Bool)
    (h : ∀ x q z : P, ∃ n : Fin 4, (run (step W D0) (x,q,()) n.val).1 = z) :
    Covers W D0 := by
  intro s x t
  obtain ⟨n,hn⟩ := h (run (step W D0) s t).1 (run (step W D0) s t).2.1 x
  exact ⟨n.val, by rw [run_add]; exact hn⟩

/-- Resultado principal: `Inv`, `Hits` y `Covers` de E5 en los dos mundos, con cero bits. -/
theorem cero_bits :
    (Inv C D0 id ∧ Hits C D0 id ∧ Covers C D0) ∧
    (Inv K D0 id ∧ Hits K D0 id ∧ Covers K D0) :=
  ⟨⟨invC, fun s => ⟨2,(alineado s.1 s.2.1).1⟩, cubre C fun x q z => (recorre x q z).1⟩,
   ⟨invK, fun s => ⟨2,(alineado s.1 s.2.1).2⟩, cubre K fun x q z => (recorre x q z).2⟩⟩

/-- La única hipótesis de E5 que falta: los códigos no separan los mundos. -/
theorem no_apart : ¬ Apart C K (id : P → P) id := fun h => h 0 0 rfl rfl

end E5SinApart

#print axioms E5SinApart.cero_bits
#print axioms E5SinApart.no_apart
#print axioms E5SinApart.alineado
