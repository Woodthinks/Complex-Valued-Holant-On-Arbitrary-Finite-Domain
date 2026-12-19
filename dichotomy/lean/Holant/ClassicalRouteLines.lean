import Holant.ClassicalDisplay

/-!
# Scalar-free keys for controlled paths

A family of vectors is rigid when any proportional nonzero members
are equal. Applying the Gram test to its line projections forces all
distinct nonzero vectors to be orthogonal. These lines form an actual
copiable register with bounded cardinality.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display

variable {A X I : Type} [Fintype I] [Fintype A] [Fintype X] [DecidableEq X]
  {E : I → Op A} {v : I → X → ℂ}

def line (u : X → ℂ) : Op X :=
  powerAt (Matrix.posSemidef_vecMulVec_self_star u) 0

theorem line_image (u w : X → ℂ) :
    w ∈ LinearMap.range (line u).mulVecLin ↔ ∃ c : ℂ, w = c • u := by
  let B : Matrix X Unit ℂ := Matrix.of fun i _ => u i
  have he : vecMulVec u (star u) = B * Bᴴ := by
    ext x y
    simp [B,Matrix.mul_apply,Matrix.vecMulVec_apply]
  rw [line,Change.power_range,he,gram_image]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z (),funext fun x => by simp [B,Matrix.mulVec,dotProduct,mul_comm]⟩
  rintro ⟨c,rfl⟩
  exact ⟨fun _ => c,funext fun x => by simp [B,Matrix.mulVec,dotProduct,mul_comm]⟩

theorem line_pos (u : X → ℂ) : (line u).PosSemidef := powerAt_pos _ _

theorem line_idem (u : X → ℂ) : line u * line u = line u := by
  rw [line,powerAt_mul,zero_add]

theorem line_fixes (u : X → ℂ) : line u *ᵥ u = u := by
  obtain ⟨x,hx⟩ := (line_image u u).mpr ⟨1,(one_smul _ _).symm⟩
  rw [Matrix.mulVecLin_apply] at hx
  calc
    _ = line u *ᵥ (line u *ᵥ x) := by rw [hx]
    _ = _ := by rw [Matrix.mulVec_mulVec,line_idem,hx]

theorem line_zero (u : X → ℂ) : line u = 0 ↔ u = 0 := by
  constructor
  · intro he
    have hx := line_fixes u
    rw [he,Matrix.zero_mulVec] at hx
    exact hx.symm
  rintro rfl
  have h (x : X → ℂ) : line (0 : X → ℂ) *ᵥ x = 0 := by
    obtain ⟨c,hc⟩ := (line_image 0 (line 0 *ᵥ x)).mp ⟨x,rfl⟩
    rwa [smul_zero] at hc
  exact Matrix.ext_of_mulVec_single fun i => by rw [h,Matrix.zero_mulVec]

def Rigid (v : I → X → ℂ) : Prop :=
  ∀ i j (c : ℂ), v i ≠ 0 → v j ≠ 0 → v i = c • v j → v i = v j

omit [Fintype I] in
theorem Rigid.same (h : Rigid v) (i j : I) : line (v i) = line (v j) ↔ v i = v j := by
  refine ⟨fun he => ?_,congrArg line⟩
  by_cases hi : v i = 0
  · exact hi.trans ((line_zero _).mp (he.symm.trans ((line_zero _).mpr hi))).symm
  have hj : v j ≠ 0 := fun hj => hi ((line_zero _).mp (he.trans ((line_zero _).mpr hj)))
  obtain ⟨c,hc⟩ := (line_image (v j) (v i)).mp (by
    rw [← he]
    exact ⟨v i,line_fixes _⟩)
  exact h i j c hi hj hc

variable {J : Type} [Fintype J]
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D X} [DecidableEq A] [DecidableEq I]

def Encodes (v : I → X → ℂ) (u : J → X → ℂ) :=
  Function.Injective u ∧ ∀ w, (∃ i, v i = w) ∧ w ≠ 0 ↔ ∃ j, u j = w

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem relabel {u : J → X → ℂ} (h : Rigid v) (hu : Encodes v u) :
    ∃ e : J ≃ Name (fun i => line (v i)),
      ∀ j, named (fun i => line (v i)) (e j) = line (u j) := by
  have hk (j : J) := (hu.2 (u j)).mpr ⟨j,rfl⟩
  choose r hr using fun j => (hk j).1
  let f : J → Name (fun i => line (v i)) :=
    fun j => ⟨⟨line (u j),r j,congrArg line (hr j)⟩,fun hz => (hk j).2 ((line_zero _).mp hz)⟩
  have hf : Function.Injective f := by
    intro i j he
    have hp : line (u i) = line (u j) := congrArg (named _) he
    rw [← hr,← hr j] at hp
    exact hu.1 ((hr i).symm.trans (((h.same _ _).mp hp).trans (hr j)))
  have hg : Function.Surjective f := by
    intro p
    obtain ⟨i,hi⟩ := named_exists p
    have hn : v i ≠ 0 := fun hz => named_live p (hi.symm.trans ((line_zero _).mpr hz))
    obtain ⟨j,hj⟩ := (hu.2 _).mp ⟨⟨i,rfl⟩,hn⟩
    exact ⟨j,named_injective _ ((congrArg line hj).trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨hf,hg⟩,fun _ => rfl⟩

theorem bounded {u : J → X → ℂ} (H : Physical S) (k : Code S P E)
    (h : Rigid v) (hu : Encodes v u)
    (hg : (P.pair Q).Allows S
      (Register.control E (fun i => vecMulVec (v i) (star (v i))))) :
    Fintype.card J ≤ Fintype.card X ∧ Code S Q (fun j => line (u j)) ∧
      (P.pair Q).Allows S
        (Reader.controlled E (fun j => line (u j))
          (fun i j => if v i = u j then 1 else 0)) := by
  obtain ⟨e,he⟩ := relabel h hu
  let M := fun i => line (v i)
  have ht : (P.pair Q).Allows S (Register.control E M) :=
    powered H k.sectors (fun _ => Matrix.posSemidef_vecMulVec_self_star _) hg 0
  have hc := copied H k.sectors (M := M) (fun _ => line_pos _) (fun _ => line_idem _) ht
  have hs : Sectors (fun j => line (u j)) := by
    refine ⟨fun j => (line_pos _).isHermitian.eq,fun j => line_idem _,?_,?_⟩
    · intro i j hij
      rw [← he,← he j]
      exact hc.sectors.orth _ _ (e.injective.ne hij)
    intro j
    rw [← he]
    exact hc.sectors.live _
  refine ⟨hs.bound,⟨hs,?_⟩,?_⟩
  · have hh : Register.control (fun j => line (u j)) (fun j => line (u j)) =
        Register.control (named M) (named M) := by
      exact Fintype.sum_equiv e _ _ fun j => by dsimp only [M]; rw [he]
    rw [hh]
    exact hc.equality
  rw [← relation_control] at ht
  refine Eq.mp (congrArg ((P.pair Q).Allows S) ?_) ht
  rw [Reader.controlled,Reader.controlled]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  refine Fintype.sum_equiv e _ _ fun j => ?_
  obtain ⟨r,hr⟩ := ((hu.2 (u j)).mpr ⟨j,rfl⟩).1
  simp only [relation,M,he,← hr,h.same]

end Route

end Holant.Pauli

