import Holant.PlacementImage
import Holant.ChannelCompressed
import Holant.ChannelDefect

/-!
# A failed channel on a supplied network

The output support alone needs algebraic coordinates. The register
obstruction can initially have arbitrary complex entries.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Placement
open Holant.Interpolation Rank Oracle Channel Channel.Register Matrix
variable {C D X Y Z L K U : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty D]
variable [Fintype Z] [DecidableEq Z] [Fintype L] [DecidableEq L] [Fintype K]
variable {B : Bundle C} {S : Set (Gate B D)} {code answer : U → Word}

theorem from_channel {P : Placement C D X} {Q : Placement C D Y}
    {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ} {i : Matrix X Z ℂ} {j : Matrix Y L ℂ}
    [Nonempty Z] (legal : ∃ a, Matches code answer a)
    (s : FiniteSupply true (Matches code answer) S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (B.port c))
    (h : Common S) (ha : ∀ T ∈ S, OpenCone S B Tᴴ)
    (c : Compression V W i j) (hi : Entries i) (hf : ¬ IsProjection W)
    (hv : (P.pair Q).Allows S (choi V)) : Hard code answer := by
  obtain ⟨E,L,T,R,e,t,m⟩ := P.access c.first hi (c.first_allows hv) s one inh h
  obtain ⟨I,u,F,r,g⟩ := compressed_obstruction c ha hv hf t.field m
  exact P.register_hard E L T e legal t r g

omit [Fintype C] [DecidableEq C] in
theorem cover_channel {F : Alphabet D} (g : Gadget F) {P : Placement Bool D X}
    {Q : Placement Bool D Y} {T : Four D} (ht : T ∈ closure (Gauge.orbit g.eval))
    (hb : Holant.Directed.Balanced T) (ha : ∀ i, IsAlgebraic ℚ (T i))
    {t : Marginal.Tensor K X Y} (d : Defect t) (hi : Entries d.A)
    (hv : (P.pair Q).Allows (start T) (choi (ofTensor t))) : HardRestriction g := by
  let _ := d.nonempty
  apply from_channel (P := P) (Q := Q) (legal g) (supply_on_cover g ht).finite
    (start_one T) (fun _ => ⟨()⟩) (start_common ha) (balanced_start hb) d.compression hi d.fails
  rw [joint_scale,Allows,encode_smul]
  exact OpenCone.smul hv _

end Holant.Cook.Directed.Placement
