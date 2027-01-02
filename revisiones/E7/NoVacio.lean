/-
Comprobación de auditoría de lean/E7.lean (commit 701f271). Lean 4.37.1.
Las hipótesis de Logic.detector_G2 admiten un modelo consistente.
Es un modelo de juguete: la caja vale siempre True. No representa a PA.
Instrucciones en README.md.
-/
import E7

namespace E7.Auditoria

def modelo : Logic.Calculus Prop where
  bot := False
  imp a b := (a → b)
  box _ := True
  pr a := a
  mp h a := h a
  comp h1 h2 := fun x => h2 (h1 x)
  share h1 h2 := fun x => h1 x (h2 x)
  necessitate _ := trivial
  distribute _ _ := fun _ _ => trivial
  introspect _ := fun _ => trivial
  diagonal := ⟨False, fun h => h.elim, fun h => h trivial⟩

theorem consistente : Logic.Consistent modelo := fun h => h

def puente : Logic.Bridge modelo Control.probe 0 where
  flash := True
  trueAt a := a = (True → False)
  meaning := by
    constructor
    · intro h; exact absurd (h ▸ trivial : True → False) (fun f => f trivial)
    · rintro ⟨n, hn⟩; rw [Control.zero n] at hn; contradiction
  meaningNot := by
    constructor
    · intro _ h; exact (h ▸ trivial : True → False) trivial
    · intro _; rfl
  search := by
    constructor
    · intro h; exact ((Tape.dark Control.probe 0).mp Control.zero h).elim
    · intro h; exact h.elim
  internal := fun _ => trivial

/-- `detector_G2` se aplica a un caso concreto. -/
theorem no_vacio : Tape.Silent Control.probe 0 ∧
    ¬ modelo.pr (modelo.imp puente.flash modelo.bot) :=
  let h := Logic.detector_G2 modelo puente consistente
  ⟨h.1, h.2.2⟩

/-- Un cálculo consistente puede probar `flash` aunque la celda calle. -/
theorem prueba_la_negacion : Logic.Consistent modelo ∧
    Tape.Silent Control.probe 0 ∧ modelo.pr puente.flash :=
  ⟨consistente, Control.zero, trivial⟩

end E7.Auditoria

#print axioms E7.Auditoria.no_vacio
#print axioms E7.Auditoria.prueba_la_negacion
