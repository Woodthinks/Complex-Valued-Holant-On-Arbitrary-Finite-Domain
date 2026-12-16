import Holant.PlacementOrder
import Holant.ShapeSource

/-! The algebraic monoid of actual ordered returns has precisely the
oriented cone. Every bundle is allowed to have its own coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Placement
open Holant.Interpolation Rank Channel Channel.Register Matrix
variable {C D X : Type} {A : Bundle C}
variable [Fintype C] [DecidableEq C] [Fintype D]
variable (P : Placement C D X)
variable (S : Set (Gate A D))

omit [Fintype C] [DecidableEq C] [Fintype D] in
theorem decode_cone [Fintype X] {T : Set (Gate P.bundle D)} {M : Gate P.bundle D}
    (h : tab M ∈ cone (tab '' T)) :
    tab (P.decode M) ∈ cone (tab '' (P.decode '' T)) := by
  apply cone_substitution (f := fun v => tab (P.decode (mat v))) (fun _ => Regular.var _)
    (fun _ _ a => ⟨a,rfl⟩) _ h
  rintro _ ⟨N,hn,rfl⟩
  exact subset_cone _ ⟨_,⟨N,hn,rfl⟩,rfl⟩

theorem encode_cone {T : Set (Op X)} {M : Op X} (h : tab M ∈ cone (tab '' T)) :
    tab (P.encode M) ∈ cone (tab '' (P.encode '' T)) := by
  apply cone_substitution (f := fun v => tab (P.encode (mat v))) (fun _ => Regular.var _)
    (fun _ _ a => ⟨a,rfl⟩) _ h
  rintro _ ⟨N,hn,rfl⟩
  exact subset_cone _ ⟨_,⟨N,hn,rfl⟩,rfl⟩

theorem closed {M : Op X} (h : tab M ∈ cone (tab '' {N | P.Allows S N})) :
    P.Allows S M := by
  apply cone_mono _ (P.encode_cone h)
  rintro _ ⟨_,⟨N,hn,rfl⟩,rfl⟩
  exact hn

variable [DecidableEq D] [DecidableEq X] [Fintype X]

def raw := P.decode '' insert 1 (realized P.bundle S)

def ordinary := Submonoid.closure (P.raw S)

omit [Fintype X] in
theorem raw_one : 1 ∈ P.raw S := by
  refine ⟨1,Set.mem_insert _ _,?_⟩
  rw [← P.encode_one,P.decode_encode]

omit [Fintype X] [DecidableEq X] in
theorem raw_common (h : Common S) : Common (P.raw S) := by
  obtain ⟨K,hK,h⟩ := plus_one_common P.bundle h
  refine ⟨K,hK,?_⟩
  rintro _ ⟨N,hN,rfl⟩ i j
  exact h N hN _ _

theorem to_seen {M : Op X} (h : P.Allows S M) : Seen (P.ordinary S) M := by
  have hh := P.decode_cone h
  rw [P.decode_encode] at hh
  apply cone_mono _ hh
  rintro _ ⟨_,⟨N,hn,rfl⟩,rfl⟩
  exact seen (R := P.ordinary S) (Submonoid.subset_closure ⟨N,Or.inr hn,rfl⟩)

variable [Nonempty D]

theorem from_ordinary (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c))
    {M : Op X} (h : M ∈ P.ordinary S) : P.Allows S M := by
  change M ∈ Submonoid.closure (P.raw S) at h
  induction h using Submonoid.closure_induction with
  | mem a ha =>
    obtain ⟨N,hN,rfl⟩ := ha
    rw [Allows,encode_decode]
    rcases hN with rfl|hn
    · obtain ⟨c,hc,h⟩ := realized_one P.bundle one inh
      exact OpenCone.of_scaled h hc
    · exact Shape.openCone hn
  | one => exact allows_one one inh
  | mul a b _ _ ha hb => exact ha.mul hb

theorem seen_iff (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c)) {M : Op X} :
    Seen (P.ordinary S) M ↔ P.Allows S M := by
  refine ⟨fun h => P.closed S (cone_mono ?_ h),P.to_seen S⟩
  rintro _ ⟨N,hn,rfl⟩
  exact subset_cone _ ⟨N,P.from_ordinary S one inh hn,rfl⟩

end Holant.Cook.Directed.Placement
