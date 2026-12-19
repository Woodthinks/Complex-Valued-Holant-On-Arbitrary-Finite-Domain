import Holant.ChannelFlagUnit
import Holant.ChannelFlagCandidates

/-!
# Assembly of fiber changes and their inverses

Both orientations at a wire are handled simultaneously. This identifies
the permitted physical group exactly with independent block frames.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Fiber

open Module Finset Matrix
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]


variable (p : D → D)

abbrev Array (K : Type) [Field K] (p : D → D) :=
  ∀ b : D, Matrix (Slot K p b) (Slot K p b) K

def gather (A : Array K p) : Matrix D D K :=
  (blockDiagonal' A).submatrix (number K p) (number K p)

theorem gather_one : gather p (1 : Array K p) = 1 := by
  rw [gather,blockDiagonal'_one,submatrix_one _ (number K p).injective]

theorem gather_mul (A B : Array K p) :
    gather p (fun b => A b * B b) = gather p A * gather p B := by
  rw [gather,gather,gather,blockDiagonal'_mul,submatrix_mul_equiv]

theorem gather_entry (A : Array K p) (b : D) (i j : Slot K p b) :
    gather p A (coord K p b i) (coord K p b j) = A b i j := by
  simp only [gather,submatrix_apply,coord,Equiv.apply_symm_apply,blockDiagonal'_apply_eq]

theorem gather_inj : Function.Injective (gather (K := K) p) := by
  intro A B h
  funext b
  ext i j
  rw [← gather_entry p A,← gather_entry p B,h]

def Stays (M : Matrix D D K) := ∀ i j, M i j ≠ 0 → p i = p j

theorem gather_stays (A : Array K p) : Stays p (gather p A) := by
  intro i j h
  obtain ⟨⟨b,x⟩,rfl⟩ := (number K p).symm.surjective i
  obtain ⟨⟨c,y⟩,rfl⟩ := (number K p).symm.surjective j
  change p (coord K p b x) = p (coord K p c y)
  rw [label K p,label K p]
  by_contra hbc
  exact h (by simp only [gather,submatrix_apply,Equiv.apply_symm_apply,
    blockDiagonal'_apply_ne _ _ _ hbc])

theorem gather_of_stays {M : Matrix D D K} (h : Stays p M) :
    ∃ A, gather p A = M := by
  let A : Array K p := fun b => M.submatrix (coord K p b) (coord K p b)
  refine ⟨A,?_⟩
  ext i j
  obtain ⟨⟨b,x⟩,rfl⟩ := (number K p).symm.surjective i
  obtain ⟨⟨c,y⟩,rfl⟩ := (number K p).symm.surjective j
  by_cases he : b = c
  · subst c
    exact gather_entry p A b x y
  · have hn : p (coord K p b x) ≠ p (coord K p c y) := by rw [label K p,label K p]; exact he
    exact (not_ne_iff.mp (mt (gather_stays p A _ _) hn)).trans (not_ne_iff.mp (mt (h _ _) hn)).symm

abbrev Charts (K : Type) [Field K] (p : D → D) := ∀ b : D, Law.Axis K (Space K p b)

def unit (c : Charts K p) : (Matrix D D K)ˣ where
  val := gather p fun b => (c b).toMatrix (standard K p b)
  inv := gather p fun b => (standard K p b).toMatrix (c b)
  val_inv := by
    rw [← gather_mul]
    simp only [Basis.toMatrix_mul_toMatrix_flip]
    exact gather_one p
  inv_val := by
    rw [← gather_mul]
    simp only [Basis.toMatrix_mul_toMatrix_flip]
    exact gather_one p

def Preserves (g : (Matrix D D K)ˣ) := Stays p g.val ∧ Stays p g.inv

theorem preserves_unit (c : Charts K p) : Preserves p (unit p c) :=
  ⟨gather_stays p _,gather_stays p _⟩

theorem preserves_iff (g : (Matrix D D K)ˣ) : Preserves p g ↔ ∃ c, unit p c = g := by
  constructor
  · rintro ⟨hv,hi⟩
    obtain ⟨A,hA⟩ := gather_of_stays p hv
    obtain ⟨B,hB⟩ := gather_of_stays p hi
    have h : (fun b => A b * B b) = 1 :=
      gather_inj p (by rw [gather_mul,gather_one,hA,hB,g.val_inv])
    have k : (fun b => B b * A b) = 1 :=
      gather_inj p (by rw [gather_mul,gather_one,hA,hB,g.inv_val])
    let u := fun b => (⟨A b,B b,congrFun h b,congrFun k b⟩ : (Matrix _ _ K)ˣ)
    choose c hc using fun b => transition_surj (standard K p b) (u b)
    have e : (fun b => (c b).toMatrix (standard K p b)) = A :=
      funext fun b => congrArg Units.val (hc b)
    refine ⟨c,Units.ext ?_⟩
    change gather p (fun b => (c b).toMatrix (standard K p b)) = g.val
    rw [e,hA]
  · rintro ⟨c,rfl⟩
    exact preserves_unit p c

theorem unit_stays (c : Charts K p) (a : Bool) (i j : D)
    (h : entry (unit p c) a i j ≠ 0) : p i = p j := by
  cases a
  · exact (preserves_unit p c).1 i j h
  · exact ((preserves_unit p c).2 j i h).symm

theorem unit_coord (c : Charts K p) (a : Bool) (b : D) (i j : Slot K p b) :
    entry (unit p c) a (coord K p b i) (coord K p b j) =
      change a (standard K p b) (c b) i j := by
  cases a
  · exact gather_entry p (fun b => (c b).toMatrix (standard K p b)) b i j
  · exact gather_entry p (fun b => (standard K p b).toMatrix (c b)) b j i


end Fiber

end Holant.Channel.Filtration