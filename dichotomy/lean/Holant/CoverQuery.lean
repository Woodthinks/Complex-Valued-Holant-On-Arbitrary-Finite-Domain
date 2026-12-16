import Holant.CoverProgram
import Holant.RationalSize
import Holant.CookHardness
import Holant.Representative

/-! Uniform queries to the covered graph. Answer cost includes the actual
binary encoding of the reduced coordinates in the fixed power basis. -/

set_option autoImplicit false
noncomputable section
namespace Holant
open Encoding Oracle
variable {X D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
variable {enc : X → Word}

namespace Encoding

theorem answer_cost {g : X → Instance F} {ε : Bool} {ok : Answer → Prop}
    (h : Builds ε ok enc (fun x => input (g x))) :
    PolyCost (fun x => (enc x).length) (fun x => (target (g x)).length) := by
  obtain ⟨k,hk⟩ := target_linear F
  have hs := h.length.smaller (g := fun x => (g x).size) (fun x => size_le (g x))
  exact ((PolyCost.const _ k).mul (hs.add (.const _ 1))).smaller (fun x => hk (g x))

theorem ordinary_query (g : X → Instance F)
    (h : Builds true (Matches input (target (F := F))) enc (fun x => input (g x))) :
    Builds true (Matches input (target (F := F))) enc (fun x => target (g x)) :=
  Builds.query g h (answer_cost h)

end Encoding

namespace CoverFamily

abbrev answers (G : Gadget F) (c : Cover) := target (G.expand c)

theorem query (G : Gadget F) {c : X → Cover}
    (h : CoverFamily true (Matches (onCover G) (answers G)) enc c) :
    Builds true (Matches (onCover G) (answers G)) enc (fun x => target (G.expand (c x))) :=
  Builds.query c (h.query_code G) (answer_cost (g := fun x => G.expand (c x)) (h.query_code G))

theorem query_on_orbit (G : Gadget F) {c : X → Cover} {U : Four D}
    (hu : U ∈ closure (Gauge.orbit G.eval))
    (h : CoverFamily true (Matches (onCover G) (answers G)) enc c) :
    Builds true (Matches (onCover G) (answers G)) enc
      (fun x => ProofData.encodeValue F ((c x).value U)) :=
  (query G h).congr fun x => (ProofData.orbit_target G U hu (c x)).symm

theorem circuit_hard (G : Gadget F)
    (hs : Builds true (Matches (onCover G) (answers G)) Cook.encode Cook.target) :
    HardRestriction G := by
  obtain ⟨A,hA⟩ := valid F
  exact Cook.hard_of_solver ⟨A,fun t => hA (G.expand t)⟩ hs

theorem reductions_at (G : Gadget F) {U : Four D} (hu : U ∈ closure (Gauge.orbit G.eval))
    (hs : Builds true (Matches (onCover G) (answers G)) Cook.encode Cook.target) :
    ProofData.ReductionsAt G U := by
  intro v
  have he : (fun c : Cover => ProofData.encodeValue F (c.value U)) = answers G :=
    funext (ProofData.orbit_target G U hu)
  rw [he]
  exact Cook.reduce_via v hs

end CoverFamily

end Holant
