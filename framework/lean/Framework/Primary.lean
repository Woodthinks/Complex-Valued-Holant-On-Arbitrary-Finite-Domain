import Framework.Mask

/-! The primary projector belonging to any exposed set of eigenvalues
is simultaneously interpolable from powers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Framework.Face
open Difference Holant.Interpolation Module Matrix
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (A : End ℂ V) (H : Set ℂ)

def proj : End ℂ V := Submodule.projection _ _ (complement A H)

theorem proj_mem {u : ℂ} {x : V} (hu : u ∈ H) (hx : x ∈ A.maxGenEigenspace u) :
    proj A H x = x :=
  Submodule.projection_apply_left (complement A H) ⟨x,part_mem hu hx⟩

theorem proj_out {u : ℂ} {x : V} (hu : u ∉ H) (hx : x ∈ A.maxGenEigenspace u) :
    proj A H x = 0 :=
  Submodule.projection_apply_right (complement A H) ⟨x,part_mem hu hx⟩

theorem decompose [DecidablePred (· ∈ H)] (unit : IsUnit A)
    (L : Dual ℂ V) (x : V) :
    ∃ f : modes A → ℕ → ℂ, orbit A 0 L x = ∑ j, f j ∧
      L (proj A H x) = ∑ j, (if j.val ∈ H then f j 0 else 0) ∧
      ∀ j, (step j.val ^ (finrank ℂ V + 1)) (f j) = 0 := by
  classical
  have m : x ∈ ⨆ μ, A.maxGenEigenspace μ := by rw [End.iSup_maxGenEigenspace_eq_top]; trivial
  let S (y : V) := ∃ f : modes A → ℕ → ℂ, orbit A 0 L y = ∑ j, f j ∧
    L (proj A H y) = ∑ j, (if j.val ∈ H then f j 0 else 0) ∧
    ∀ j, (step j.val ^ (finrank ℂ V + 1)) (f j) = 0
  refine Submodule.iSup_induction _ (motive := S) m ?_ ?_ ?_
  · intro u y hy
    by_cases e : u ∈ modes A
    · let i : modes A := ⟨u,e⟩
      refine ⟨fun j => if j=i then orbit A 0 L y else 0,by simp,?_,?_⟩
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          by_cases h : u ∈ H
          · rw [proj_mem _ _ h hy]
            simp [orbit,i,h]
          · rw [proj_out _ _ h hy,map_zero]
            simp [i,h]
        · intro j _ h
          simp [h]
        · simp
      · intro j
        by_cases h : j=i
        · subst j
          simp only [↓reduceIte,intertwines]
          rw [pow_succ',End.mul_apply,full_bound A u y hy,map_zero,map_zero]
        · simp [h]
    · have hz : A.maxGenEigenspace u = ⊥ := by
        rw [End.maxGenEigenspace_eq_genEigenspace_finrank]
        by_contra hn
        have hu := End.hasEigenvalue_of_hasGenEigenvalue (End.hasGenEigenvalue_iff.mpr hn)
        apply e
        refine (mem_modes A).mpr ⟨hu,?_⟩
        rintro rfl
        exact (spectrum.zero_notMem_iff ℂ).mpr unit (End.hasEigenvalue_iff_mem_spectrum.mp hu)
      rw [hz,Submodule.mem_bot] at hy
      exact ⟨0,by simp [hy],by simp [hy],by simp⟩
  · exact ⟨0,by simp,by simp,by simp⟩
  · intro y z fy fz
    obtain ⟨f,hf,pf,ef⟩ := fy
    obtain ⟨g,hg,pg,eg⟩ := fz
    refine ⟨fun j => f j + g j,by rw [map_add,hf,hg,Finset.sum_add_distrib],?_,
      fun j => by rw [map_add,ef,eg,add_zero]⟩
    rw [map_add,map_add,pf,pg,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> simp

variable {D : Type} [Fintype D] [DecidableEq D] {T : Matrix D D ℂ}

def matrix (T : Matrix D D ℂ) (H : Set ℂ) :=
  LinearMap.toMatrix' (proj T.toLin' H)

theorem project (unit : IsUnit T) {H : Set ℂ} (face : Exposed (modes T.toLin') H) :
    tab (matrix T H) ∈ cone (Set.range fun k : ℕ => tab (T^k)) := by
  classical
  let A : End ℂ (D → ℂ) := T.toLin'
  have hu : IsUnit A := unit.map Matrix.toLinAlgEquiv'
  let x : D × D → D → ℂ := fun i => (Pi.single i.2 (1:ℂ))
  let L := fun i : D × D => (LinearMap.proj i.1 : Dual ℂ (D → ℂ))
  choose f e p k using fun i => decompose A H hu (L i) (x i)
  refine extract face _ _ f ?_ ?_ k
  · intro i n
    have eq := congrFun (e i) n
    rw [Finset.sum_apply] at eq
    rw [← eq]
    change tab _ i = ((T.toLin' ^ (n+0)) (Pi.single i.2 1)) i.1
    rw [Nat.add_zero,← Matrix.toLin'_pow,Matrix.toLin'_apply,Matrix.mulVec_single_one]
    rfl
  · intro i
    rw [← p]
    have z : (matrix T H).toLin' = proj A H := Matrix.toLin'_toMatrix' _
    change tab _ i = ((proj A H) (Pi.single i.2 1)) i.1
    rw [← z,Matrix.toLin'_apply,Matrix.mulVec_single_one]
    rfl

end Holant.Framework.Face
