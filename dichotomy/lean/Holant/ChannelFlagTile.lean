import Holant.ChannelFlagFineRows
import Holant.ChannelFlagFormExpand

/-!
# Factorization of a fine tuple

The ordering is an equivalence from registered coordinates and the
two lists of pair endpoints onto the physical tensor positions. It
may use any order, including noncontiguous endpoints or several
positions on the same incidence.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Physical

open Matrix Finset Fiber Controlled
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] {E : R → Format D}

structure Tile (A : Fine E) (K : Type) [Field K] where
  U : Type
  [fu : Fintype U]
  [du : DecidableEq U]
  L : Type
  [fl : Fintype L]
  [dl : DecidableEq L]
  ord : U ⊕ L ⊕ L ≃ A.Position
  f : (∀ j, A.Vec (ord (.inl j))) → K
  d : (∀ j, A.Vec (ord (.inl j))) → K
  flat : Rigid.Uniform f d
  M : Rigid.Pairs K (fun j => A.Vec (ord (.inr (.inl j)))) (fun j => A.Vec (ord (.inr (.inr j))))
  N : Rigid.Pairs K (fun j => A.Vec (ord (.inr (.inl j)))) (fun j => A.Vec (ord (.inr (.inr j))))
  ns : ∀ r, Nonempty (A.Vec (ord (.inr (.inl r))))

namespace Tile

attribute [instance] fu du fl dl

variable {A : Fine E} (P : Tile A K)

def form (s : R → Bool) : Link.Form K (Carrier E) where
  U := P.U
  R := P.L
  reg i := A.site (P.ord (.inl i))
  src r := A.site (P.ord (.inr (.inl r)))
  dst r := A.site (P.ord (.inr (.inr r)))
  sign i := s (P.ord (.inl i)).1
  a r := !s (P.ord (.inr (.inl r))).1
  b r := s (P.ord (.inr (.inr r))).1
  f := P.f
  d := P.d
  flat := P.flat
  M := P.M
  N := P.N
  ns := P.ns

def pack (s : R → Bool) : A.Word ≃ (P.form s).Key :=
  (Equiv.piCongrLeft A.Vec P.ord).symm.trans
    ((Equiv.sumPiEquivProdPi (fun j => A.Vec (P.ord j))).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumPiEquivProdPi (fun j => A.Vec (P.ord (.inr j))))))

def row (s : R → Bool) : (P.form s).Key ↪ (R → D) :=
  (P.pack s).symm.toEmbedding.trans A.row

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem row_pack (s : R → Bool) (x : A.Word) : P.row s (P.pack s x) = A.row x := by
  change A.row ((P.pack s).symm (P.pack s x)) = A.row x
  rw [Equiv.symm_apply_apply]

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem range_row (s : R → Bool) : Set.range (P.row s) = Set.range A.row := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(P.pack s).symm y,rfl⟩
  rintro ⟨y,rfl⟩
  exact ⟨P.pack s y,P.row_pack _ _⟩

omit [DecidableEq R] in
theorem kernel (s : R → Bool) (rev : Bool) (B : SiteFrame E K)
    (x y : (P.form s).Key) :
    Local.kernel (Fine.acts s rev B) (P.row s x) (P.row s y) =
      (P.form s).kernel rev B x y := by
  obtain ⟨x,rfl⟩ := (P.pack s).surjective x
  obtain ⟨y,rfl⟩ := (P.pack s).surjective y
  rw [row_pack,row_pack,A.acts_kernel,← P.ord.prod_comp,Fintype.prod_sum_type,
    Fintype.prod_sum_type,← prod_mul_distrib]
  apply congrArg (_ * ·)
  refine prod_congr rfl fun r _ => ?_
  apply congrArg (· * _)
  change (Link.face rev (Link.face (s _) (B _))).val _ _ =
    (Link.face rev (Link.face (!s _) (B _))).inv _ _
  cases rev <;> cases h : s (P.ord (.inr (.inl r))).1 <;> rfl


end Tile


end Physical

end Holant.Channel.Filtration