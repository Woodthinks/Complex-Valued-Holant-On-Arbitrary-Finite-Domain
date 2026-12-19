import Holant.ChannelFlagRetainedOutput
import Holant.ChannelFlagTileReduction

/-! Realization of a normalized mark slice as a two-sided physical tile. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Change
open Matrix Finset Channel Gauge Channel.Filtration
open Ready.Retained Slot.Toral
open scoped Classical
variable {I D : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]


namespace CutProfile
variable {f : Config X → ℂ} {F : ∀ i,Rot (X i)} {u : ∀ i,X i → D}
  (T : CutProfile f F u)


open Holant.Channel.Filtration.Physical (Fine Tile)
variable [Fintype D] [DecidableEq D]
  {R : Type} [Fintype R] [DecidableEq R] {E : R → Controlled.Format D}
  (B : Fine E) (a : I ≃ B.Position) {l : I → D}
  (e : ∀ i,B.Vec (a i) ≃ {x // u i x = l i}) (w : ∀ i,B.Vec (a i))
  (hw : (productFrame F *ᵥ f) (embed e w) ≠ 0)


def tile : Tile B ℂ where
  U := T.U
  L := T.L
  ord := T.ready.survives.positions.trans a
  f := T.ket e
  d := star (T.ket e)
  flat := T.flat_ket e w
  M p := Classical.choose (T.maps e w hw p)
  N p := Classical.choose (Classical.choose_spec (T.maps e w hw p))
  ns p := ⟨w (T.first p)⟩

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem entries (p : T.L) :
    ((T.tile B a e w hw).M p).val = (T.bond e p)ᵀ ∧
    ((T.tile B a e w hw).N p).val = (T.bond e p)ᴴ ∧
    Link.DualPair ((T.tile B a e w hw).M p) ((T.tile B a e w hw).N p) :=
  Classical.choose_spec (Classical.choose_spec (T.maps e w hw p))

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem cohesive : (T.tile B a e w hw).cohesive :=
  fun p => (T.entries B a e w hw p).2.2

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem represents (s : R → Bool) (g : (R → D) → ℂ)
    (hg : ∀ x,g (B.row x) = (productFrame F *ᵥ f) (embed e (fun i => x (a i)))) :
    (T.tile B a e w hw).Represents s g (star g) := by
  let P := T.tile B a e w hw
  intro rev y
  obtain ⟨x,rfl⟩ := (P.pack s).surjective y
  rw [P.row_pack]
  cases rev
  · change g (B.row x) = T.ket e (fun i => x (a i.val)) *
      ∏ p : T.L, ((T.tile B a e w hw).M p).val (x (a (T.last p))) (x (a (T.first p)))
    rw [hg,T.product e]
    exact congrArg (_ * ·) (prod_congr rfl fun p _ => by rw [(T.entries B a e w hw p).1]; rfl)
  change star (g (B.row x)) = star (T.ket e (fun i => x (a i.val))) *
    ∏ p : T.L, ((T.tile B a e w hw).N p).val (x (a (T.last p))) (x (a (T.first p)))
  rw [hg,T.product e,star_mul,mul_comm,star_prod]
  exact congrArg (_ * ·) (prod_congr rfl fun p _ => by rw [(T.entries B a e w hw p).2.1]; rfl)

end CutProfile
end Holant.Pauli.Change
