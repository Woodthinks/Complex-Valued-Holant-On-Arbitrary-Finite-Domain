import Holant.PlacementDouble
import Holant.ChannelCrossing

/-! Dualizing a boundary reverses every one of its variances. The
reshuffle of a channel is implemented by complementary port permutations. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Placement
open Bundle Channel Channel.Register Matrix
variable {C D X Y : Type} {A : Bundle C}
variable (P : Placement C D X) (Q : Placement C D Y)

def dual : Placement C D X := ⟨P.bundle,P.exit,P.basis⟩

theorem encode_reverse (M : Op (X × Y)) :
    (P.pair Q.dual).encode (reverseLast M) = (P.pair Q).encode M := by
  ext x y
  let l := (separate _ _ _ x).1
  let r : State Q.bundle D := (separate _ _ _ x).2
  let m := (separate _ _ _ y).1
  let n : State Q.bundle D := (separate _ _ _ y).2
  change M (P.view l m,Q.basis (flip Q.exit n r)) (P.view m l,Q.basis (flip Q.exit r n)) = _
  rw [Q.exit_flip n r,Q.exit_flip r n]
  rfl

theorem cross (x y u v : State P.bundle D) :
    flip P.sign (flip P.sign x y) (flip P.sign u v) = flip P.sign x v := by
  funext c i
  cases e : P.sign c i <;> simp [flip,e]

theorem encode_shuffle (M : Op (X × X)) :
    (P.pair P).encode (Channel.shuffle M) =
      relabel (transfer P.sign) (transfer P.exit) ((P.pair P.dual).encode M) := by
  ext x y
  obtain ⟨⟨x₁,x₂⟩,rfl⟩ := (separate P.bundle P.bundle D).symm.surjective x
  obtain ⟨⟨y₁,y₂⟩,rfl⟩ := (separate P.bundle P.bundle D).symm.surjective y
  change _ = (P.pair P.dual).encode M (pull (transfer P.sign) (merge x₁ x₂))
    (pull (transfer P.exit) (merge y₁ y₂))
  rw [transfer_flip,transfer_flip,P.exit_flip,P.exit_flip]
  change _ = M
    (P.basis (flip P.sign (flip P.sign x₁ x₂) (flip P.sign y₂ y₁)),
      P.basis (flip P.exit (flip P.sign x₂ x₁) (flip P.sign y₁ y₂)))
    (P.basis (flip P.sign (flip P.sign y₂ y₁) (flip P.sign x₁ x₂)),
      P.basis (flip P.exit (flip P.sign y₁ y₂) (flip P.sign x₂ x₁)))
  simp only [exit_flip,cross]
  rfl

variable [Fintype C] [DecidableEq C] [Fintype D] {S : Set (Gate A D)}
variable {P Q}

theorem Allows.reverse {M : Op (X × Y)} (h : (P.pair Q).Allows S M) :
    (P.pair Q.dual).Allows S (reverseLast M) := by
  rwa [Allows,encode_reverse]

theorem Allows.turn {M : Op (X × X)} (h : (P.pair P.dual).Allows S M) :
    (P.pair P).Allows S (Channel.shuffle M) := by
  rw [Allows,encode_shuffle]
  exact OpenCone.relabel h _ _

variable {ι : Type} {β : ι → Type} (p : ∀ i, Placement C D (β i))
variable [DecidableEq D] [Nonempty D] (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c))
    (ha : ∀ T ∈ S, OpenCone S A Tᴴ)

theorem returns_closed : (returns p one inh ha).Closed :=
  fun a _ h => (fold p a).closed S h

theorem displays [Fintype X] [DecidableEq X] (a : Mixing.Tag β X) :
    Displays ((fold p a).ordinary S) (returns p one inh ha) a :=
  fun M => ((fold p a).seen_iff S one inh (M := M)).symm

end Holant.Cook.Directed.Placement
