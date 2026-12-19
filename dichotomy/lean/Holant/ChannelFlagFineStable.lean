import Holant.ChannelFlagFineRows

/-!
# Stability of fine tuples under product frames

The stamp records one classical block and all individual labels, hence
determines membership in a fine tuple. Every matrix coefficient outside
the corresponding subspace is zero, for both orientations.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Physical

open Matrix Finset Fiber Controlled
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] {E : R → Format D}

namespace Fine

variable (A : Fine E)

def stamp (L : Format D) (x : D) : Σ b, L.Pos b → D :=
  let e := L.cover.symm x
  ⟨e.1,fun i => L.mark e.1 i (e.2 i)⟩

omit [Fintype D] [DecidableEq D] in
theorem stamp_slot (L : Format D) (b : L.Block) (x : Axes.Word (L.X b)) :
    stamp L (L.slot b x) = ⟨b,fun i => L.mark b i (x i)⟩ := by
  change stamp L (L.cover ⟨b,x⟩) = _
  exact congrArg (fun x : Σ b, Axes.Word (L.X b) => (⟨x.1,fun j => L.mark x.1 j (x.2 j)⟩ : Σ b,L.Pos b → D)) (L.cover.symm_apply_apply ⟨b,x⟩)

theorem stamp_preserved (L : Format D) {q : Format.Coord K L} (hq : L.Preserves q)
    (s : Bool) (x y : D) (h : Fiber.entry (L.joint q) s x y ≠ 0) :
    stamp L x = stamp L y := by
  obtain ⟨⟨b,v⟩,rfl⟩ := L.cover.surjective x
  obtain ⟨⟨c,w⟩,rfl⟩ := L.cover.surjective y
  by_cases hb : b = c
  · subst c
    rw [show L.cover ⟨b,v⟩ = L.slot b v from rfl,
      show L.cover ⟨b,w⟩ = L.slot b w from rfl,stamp_slot,stamp_slot]
    apply congrArg (fun k => Sigma.mk b k : (L.Pos b → D) → Σ b, L.Pos b → D)
    funext i
    cases s
    · have hn : (Axes.together (q b)).val v w ≠ 0 := fun e =>
        h ((Sum.same L.cover (fun k => (Axes.together (q k)).val) b v w).trans e)
      exact (hq b i).1 _ _ (fun e => hn (prod_eq_zero (mem_univ i) e))
    have hn : (Axes.together (q b)).inv w v ≠ 0 := fun e =>
      h ((Sum.same L.cover (fun k => (Axes.together (q k)).inv) b w v).trans e)
    exact ((hq b i).2 _ _ (fun e => hn (prod_eq_zero (mem_univ i) e))).symm
  exfalso
  cases s
  · exact h (Sum.diff L.cover (fun k => (Axes.together (q k)).val) hb v w)
  exact h (Sum.diff L.cover (fun k => (Axes.together (q k)).inv) (Ne.symm hb) w v)

omit [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R] in
theorem member (x : R → D) :
    x ∈ Set.range A.row ↔ ∀ i, stamp (E i) (x i) = ⟨A.block i,A.label i⟩ := by
  constructor
  · rintro ⟨z,rfl⟩ i
    exact (stamp_slot (E i) (A.block i) (fun j => (z ⟨i,j⟩).val)).trans
      (congrArg (fun k => Sigma.mk (A.block i) k) (funext fun j => (z ⟨i,j⟩).property))
  intro h
  have e (i : R) : ∃ z : ∀ j, A.Vec ⟨i,j⟩,
      (E i).slot (A.block i) (fun j => (z j).val) = x i := by
    obtain ⟨⟨b,v⟩,hv⟩ := (E i).cover.surjective (x i)
    have t := h i
    rw [← hv,show (E i).cover ⟨b,v⟩ = (E i).slot b v from rfl,stamp_slot] at t
    have hb : b = A.block i := congrArg Sigma.fst t
    subst b
    have hl : (fun j => (E i).mark (A.block i) j (v j)) = A.label i := by simpa using t
    exact ⟨fun j => ⟨v j,congrFun hl j⟩,hv⟩
  choose z hz using e
  exact ⟨fun j => z j.1 j.2,funext hz⟩

omit [DecidableEq R] in
theorem stable (s : R → Bool) (rev : Bool) (B : SiteFrame E K) (x y : R → D)
    (h : Local.kernel (acts s rev B) x y ≠ 0) :
    x ∈ Set.range A.row ↔ y ∈ Set.range A.row := by
  rw [member,member]
  have e (i : R) : stamp (E i) (x i) = stamp (E i) (y i) := by
    have he : (E i).Preserves (restore E B i) := fun b j => Tag.assembled _ _
    have hn : acts s rev B i (x i) (y i) ≠ 0 := (prod_ne_zero_iff.mp h) i (mem_univ i)
    unfold acts at hn
    cases e : s i <;> cases rev <;> rw [e] at hn
    · exact stamp_preserved (E i) he false _ _ hn
    · exact stamp_preserved (E i) he true _ _ hn
    · exact stamp_preserved (E i) he true _ _ hn
    · exact stamp_preserved (E i) he false _ _ hn
  simp only [e]


end Fine


end Physical

end Holant.Channel.Filtration