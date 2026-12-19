import Holant.SixPool
import Holant.ChannelFlagLocalRank
import Holant.ChannelFlagCoding
import Holant.DescentSize

/-!
# The occupied-coordinate bound at a recursive chart

Before changing basis the number of coordinates occurring on an edge
bounds either local rank. After restriction, both orientations use the
same initial segment whose length is this common rank at the limit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)
open Channel.Filtration
open Channel.Filtration.Physical (Input edge)

variable {W : Type} {I : W → Type} {pin : (Σ v, I v) ≃ C × Bool}
  {k : Type} [Field k] {v : Descent.Place k}

omit [DecidableEq C] [DecidableEq D] in
theorem sizes {B : Type} [Zero B] (pin : (Σ v, I v) ≃ C × Bool) (f : Input B D I) :
    Descent.size pin f = ∑ c, #{d | Descent.Occurs pin f (c,d)} := by
  simp only [Descent.size,Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]

variable [Fintype W] [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Nonempty D]

omit [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)] in
theorem occupied_input (pin : (Σ v,I v) ≃ C × Bool) (X : Input v.A D I) (c : C) :
    let T := Many.Local.tensor pin (Descent.complexify v X)
    (row T c).rank ≤ #{d | Descent.Occurs pin X (c,d)} := by
  intro T
  apply Matrix.rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro d hd
  have hv : ¬ Descent.Occurs pin X (c,d) := fun h => hd (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
  funext i
  change Select.rho (flat T) (c,false) d i = 0
  rw [Select.one_formula]
  refine Finset.sum_eq_zero fun z _ => ?_
  split
  · rename_i h
    suffices flat T z = 0 from by rw [this,zero_mul]
    by_contra hn
    change Packed.ofOperator (Local.tensor pin (Descent.complexify v X)) z ≠ 0 at hn
    rw [Packed.ofOperator_tensor] at hn
    obtain ⟨⟨u,j⟩,he⟩ := pin.surjective (c,false)
    have hl := Finset.prod_ne_zero_iff.mp hn u (Finset.mem_univ u)
    refine hv ⟨u,Physical.layout pin D z u,j,?_,congrArg Prod.fst he,?_⟩
    · intro hx
      apply hl
      simp [Descent.complexify,hx]
    change z (pin ⟨u,j⟩) = d
    rwa [he]
  rfl

variable (p : Pure pin T) (hn : T ≠ 0) (hb : Balanced T) (H : Pauli.Physical (start T))

theorem Pure.kept_eq (i : Σ v,I v) :
    let N := Six.pooled H (p.sites hn hb H)
    (N.oriented i).n = (Select.rho (flat T) (pin i)).rank := by
  obtain ⟨c,hc,he⟩ := p.rho hn i
  dsimp only
  rw [he,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
  exact (Six.pooled H (p.sites hn hb H)).oriented i |>.dim.symm

theorem Pure.occupied {X : Input v.A D I}
    (hl : T ∈ closure (orbit (Local.tensor pin (Descent.complexify v X)))) :
    let N := Six.pooled H (p.sites hn hb H)
    (∑ c : C, Fintype.card (N.Kept (pin.symm (c,false)))) ≤ Descent.size pin X := by
  rw [sizes]
  refine Finset.sum_le_sum fun c _ => ?_
  change Fintype.card (Fin ((Six.pooled H (p.sites hn hb H)).oriented (pin.symm (c,false))).n) ≤ _
  rw [Fintype.card_fin,p.kept_eq hn hb H,pin.apply_symm_apply]
  exact (rho_rank_limit _ hl).trans (occupied_input _ _ _)

theorem Pure.pad_occupied {K : Type} [Zero K] {X : Input v.A D I}
    (hl : T ∈ closure (orbit (Local.tensor pin (Descent.complexify v X))))
    (f : ∀ u, Change.Config (Pauli.Local I (Six.pooled H (p.sites hn hb H)).Kept u) → K) :
    Descent.size pin ((Six.pooled H (p.sites hn hb H)).pad f) ≤ Descent.size pin X := by
  let N := Six.pooled H (p.sites hn hb H)
  apply le_trans _ (p.occupied hn hb H hl)
  rw [sizes]
  refine Finset.sum_le_sum fun c _ => ?_
  let t := pin.symm (c,false)
  have he : #(Finset.univ.image (N.code t)) = Fintype.card (N.Kept t) :=
    (Finset.card_image_of_injective _ (N.code t).injective).trans Finset.card_univ
  apply le_trans _ he.le
  apply Finset.card_le_card
  intro d hd
  obtain ⟨u,r,i,hr,hi,rfl⟩ := (Finset.mem_filter.mp hd).2
  obtain ⟨x,rfl,_⟩ := N.pad_ne f hr
  have hm : (N.oriented ⟨u,i⟩).n = (N.oriented t).n := by
    change ((Six.pooled H (p.sites hn hb H)).oriented ⟨u,i⟩).n = ((Six.pooled H (p.sites hn hb H)).oriented (pin.symm (c,false))).n
    rw [p.kept_eq hn hb H,p.kept_eq hn hb H,pin.apply_symm_apply]
    change (pin ⟨u,i⟩).1 = c at hi
    have e : pin ⟨u,i⟩ = (c,(pin ⟨u,i⟩).2) := Prod.ext hi rfl
    rw [e]
    cases (pin ⟨u,i⟩).2
    · rfl
    exact ((Matrix.rank_transpose _).symm.trans (congrArg Matrix.rank (rho_edge hb (c,false))))
  let y : N.Kept t := Fin.cast hm (x i)
  refine Finset.mem_image.mpr ⟨y,mem_univ _,?_⟩
  change N.code t y = N.code ⟨u,i⟩ (x i)
  apply (Fintype.equivFin D).injective
  apply Fin.ext
  rw [N.code_number,N.code_number]
  rfl

end Holant.Many.Restart
