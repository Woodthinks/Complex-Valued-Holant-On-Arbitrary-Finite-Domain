import Holant.PlacementLayers
import Holant.PlacementBlock
import Holant.RankPair

/-!
# Access to both copies of a supported output

A polynomially accessible projection need not be an ordinary word.
Move it to the image of an actual word, and use the same change of
coordinates on each copy. All rational corrections are paid for.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Placement
open Holant.Interpolation Rank Oracle Channel Channel.Register Matrix
open scoped Kronecker
variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty D] [Nonempty X]
variable {B : Bundle C} {S : Set (Gate B D)} {ok : Answer → Prop}
variable (P : Placement C D Y) {A : Matrix Y X ℂ}

theorem access (e : Aᴴ * A = 1) (ha : Entries A) (m : P.Allows S (A * Aᴴ))
    (s : FiniteSupply true ok S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (B.port c))
    (h : Common S) :
    ∃ (E : Matrix Y X ℂ) (L : Matrix X Y ℂ) (T : Submonoid (Op (Y × Y)))
      (R : Submonoid (Op (X × X))), L * E = 1 ∧ Source (P.represented E L T ok) R ∧
        ∀ M, (P.pair P).Allows S (TwoWire.embed A Aᴴ M) ↔ Seen R M := by
  have ho := P.source s one inh h
  have ts := Offers.denominators ((P.pair P).source s one inh h)
  have hp : A*Aᴴ * (A*Aᴴ) = A*Aᴴ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,e,Matrix.one_mul]
  obtain ⟨T,lt,t,u,Q,_,hq,⟨w⟩⟩ := Rank.sides ts ho.field (P.ordinary_side one inh)
    hp (iso_nonzero e) (P.to_seen S m) (ha.product ha.adj)
  let r := w.doubled e rfl ha hq
  refine ⟨w.i*A,Aᴴ*w.j,T,r.image,w.left e rfl,r.source t,?_⟩
  have eq : ∀ N, Seen T N ↔ (P.pair P).Allows S N := by
    intro N
    rw [← (P.pair P).seen_iff S one inh,← denominators_seen (R := (P.pair P).ordinary S)]
    refine ⟨fun hn => cone_mono ?_ hn,seen_mono lt⟩
    rintro _ ⟨Z,hz,rfl⟩
    exact u _ hz
  have hi := (P.seen_iff S one inh).mp w.ic
  have hj := (P.seen_iff S one inh).mp w.jc
  intro M
  rw [r.seen_iff,eq]
  change _ ↔ (P.pair P).Allows S (TwoWire.embed (w.i * A) (Aᴴ * w.j) M)
  constructor
  · intro hm
    rw [embed_sides]
    exact ((hi.pair hi).mul hm).mul (hj.pair hj)
  intro hm
  rw [← w.undo e rfl M]
  exact ((hj.pair hj).mul hm).mul (hi.pair hi)

end Holant.Cook.Directed.Placement
