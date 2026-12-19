import Holant.ChannelFlagGrade
import Holant.ListedAverage

/-! The quotient of a fixed domain by the equality pattern of rational heights. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data

def refined (p : D → D) (w : D → ℚ) (i : D) : D :=
  (Book.fixed D).firstOf (fun j => p i = p j ∧ w i = w j) ⟨i,rfl,rfl⟩

omit [DecidableEq D] [Nonempty D] in
theorem refined_iff (p : D → D) (w : D → ℚ) (i j : D) :
    refined p w i = refined p w j ↔ p i = p j ∧ w i = w j := by
  have z (k : D) : p k = p (refined p w k) ∧ w k = w (refined p w k) :=
    (Book.fixed D).first_valid (fun a => p k = p a ∧ w k = w a) ⟨k,rfl,rfl⟩
  constructor
  · intro e
    have h := z i
    rw [e] at h
    exact ⟨h.1.trans (z j).1.symm,h.2.trans (z j).2.symm⟩
  rintro ⟨a,b⟩
  apply ((Book.fixed D).first_iff (fun k => p j = p k ∧ w j = w k) ⟨j,rfl,rfl⟩ _).mp
  rw [← a,← b]
  exact ((Book.fixed D).first_iff _ _ _).mpr rfl

variable {X : Type} {enc : X → Word}

omit [DecidableEq D] in
theorem refined_bits {p : X → D → D} {w : X → D → ℚ}
    (hp : Tests enc p) (hw : ∀ i, RatBits enc (fun x => w x i)) :
    Tests enc (fun x => refined (p x) (w x)) := by
  have t (i : D) : Tests enc (fun x => refined (p x) (w x) i) := by
    apply Book.known
    unfold refined
    apply Book.select (list_fixed D _)
    intro Y c r j hr hj
    have v := Book.known hj
    have g : RatBits c (fun y => w (r y) (j y)) :=
      v.branch (fun i y => Encoding.rational (w (r y) i)) (fun i => (hw i).read r hr)
    exact ((hp.read r hr).map₂ v (fun f k => f i = f k)).and (((hw i).read r hr).eq g)
  apply Known.finite
  intro q
  exact (Known.all (fun i => (t i).map (· = q i))).iff (fun _ => funext_iff.symm)

end Data
end Holant.Channel.Filtration
