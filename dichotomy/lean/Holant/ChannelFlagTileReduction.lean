import Holant.ChannelFlagCoupled
import Holant.ChannelFlagSurvey

/-!
# Descending one fine tuple

The indexing of physical positions is held fixed throughout reduction.
In particular the new pair maps use exactly the same carriers and
endpoint signs. Their inverses are tracked by the specialization data.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Holant.Channel.Filtration.Physical
open Matrix Finset Rigid Controlled
open scoped Classical

variable {O L K R D : Type} [CommRing O] [Field L] [Field K]
    [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
    {E : R → Format D}

def Fine.mass (A : Fine E) (h l : Local.Data O R D) :=
  ∑ z : A.Word,l (A.row z) * h (A.row z)

namespace Tile
variable {A : Fine E} (P : Tile A L)
    {s : R → Bool} {h l : Local.Data O R D}
    {φ : O →+* L} {ρ : O →+* K}

abbrev Reg (i : P.U) := A.Vec (P.ord (.inl i))
abbrev Src (j : P.L) := A.Vec (P.ord (.inr (.inl j)))
abbrev Dst (j : P.L) := A.Vec (P.ord (.inr (.inr j)))

def table (s : R → Bool) (h : Local.Data O R D) : Pieces.Data O (Word P.Reg) P.Src P.Dst :=
  fun r x y => h (P.row s (r,x,y))

omit [Fintype D] in
theorem mass (s : R → Bool) (h l : Local.Data O R D) :
    A.mass h l = Pieces.mass (P.table s h) (P.table s l) := by
  let f : (P.form s).Key → O := fun x => l (P.row s x) * h (P.row s x)
  have he : A.mass h l = ∑ x,f x := by
    rw [← (P.pack s).sum_comp f]
    simp only [Fine.mass,f,P.row_pack]
  rw [he,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Pieces.mass]
  rfl

structure Reduction (φ : O →+* L) (ρ : O →+* K)
    (s : R → Bool) (h l : Local.Data O R D) where
  f : Word P.Reg → K
  d : Word P.Reg → K
  M : Pairs K P.Src P.Dst
  N : Pairs K P.Src P.Dst
  flat : Uniform f d
  primal : Pieces.Factor ρ (P.table s h) f (fun j => (M j).val)
  dual : Pieces.Factor ρ (P.table s l) d (fun j => (N j).val)
  paths : ∀ j,Link.Specializes φ ρ (P.M j) (M j)
  witness : Pieces.Witness φ ρ (P.table s h) (P.table s l) P.f P.d P.M P.N f d M N

def cohesive : Prop := ∀ j,Link.DualPair (P.M j) (P.N j)

omit [Fintype D] in
theorem reduce (hφ : Function.Injective φ) (hρ : ∀ z,ρ z ≠ 0 → IsUnit z)
    (hr : P.Represents s (φ ∘ h) (φ ∘ l)) (hc : P.cohesive)
    (hm : ρ (A.mass h l) ≠ 0) : Nonempty (P.Reduction φ ρ s h l) := by
  let _ : ∀ j,Nonempty (P.Src j) := P.ns
  rw [P.mass s] at hm
  have hf : Pieces.Factor φ (P.table s h) P.f (fun j => (P.M j).val) :=
    fun r x y => hr false (r,x,y)
  have hd : Pieces.Factor φ (P.table s l) P.d (fun j => (P.N j).val) :=
    fun r x y => hr true (r,x,y)
  obtain ⟨f,d,M,N,h₀,h₁,h₂,h₃,⟨e⟩⟩ := Pieces.descend φ hφ ρ hρ hf hd P.flat hc hm
  exact ⟨⟨f,d,M,N,h₀,h₁,h₂,h₃,e⟩⟩

variable {P} (g : P.Reduction φ ρ s h l)

def Reduction.tile : Tile A K where
  U := P.U
  L := P.L
  ord := P.ord
  f := g.f
  d := g.d
  flat := g.flat
  M := g.M
  N := g.N
  ns := P.ns

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem Reduction.represents : g.tile.Represents s (ρ ∘ h) (ρ ∘ l) := by
  rintro (_|_) ⟨r,x,y⟩
  · exact g.primal r x y
  exact g.dual r x y

end Tile
end Holant.Channel.Filtration.Physical
