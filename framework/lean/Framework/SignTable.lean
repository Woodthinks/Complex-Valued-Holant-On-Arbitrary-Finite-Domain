import Framework.SignBalance
import Framework.CosetNetwork
import Framework.Rows

/-! A scalar binary table and a sufficient tractability test on any finite state group. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
noncomputable section
namespace Holant.Framework.Signs
open Structure Matrix

variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

def Table : Set (Set (Matrix D D ℂ)) :=
  insert (scalarOrbit 0) (scalarOrbit '' {M | M ∈ ordinary F ∧ M ≠ 0})

variable (h : ∀ i, Fixed (F.entry i))
include h

theorem condition [AddGroup D] (m : ∀ i, Translate.Flat (F.entry i)) : Directed.Passes F := by
  intro G
  apply Translate.passes _ (balanced (output h G))
  apply Translate.network
  rintro (_|i)
  · exact Translate.wire_flat
  exact m _

theorem off_diagonal (G : Diagram F Bool) {i j : D} (n : i ≠ j) : bend G i j=0 := by
  by_contra a
  have p := (output h G).even _ a (pick i)
  rw [Fintype.sum_bool] at p
  change pick i j+pick i i=0 at p
  simp [pick,n] at p

theorem uniform (G : Diagram F Bool) (i j : D) : bend G i i=bend G j j := by
  have u := (output h G).perm (Equiv.swap j i) (fun _ => j)
  simpa [bend,Function.comp_def] using u

variable [Nonempty D]

theorem scalar {M} (m : M ∈ ordinary F) : ∃ a : ℂ, a • (1:Matrix D D ℂ)=M := by
  obtain ⟨G,rfl⟩ := m
  obtain ⟨i⟩ := (inferInstance : Nonempty D)
  refine ⟨bend G i i,?_⟩
  ext s t
  rw [Matrix.smul_apply,one_apply,smul_eq_mul]
  by_cases p : s=t
  · subst t;rw [ite_eq_left rfl,mul_one];exact uniform F h G _ _
  rw [ite_eq_right p,mul_zero,off_diagonal F h G p]

theorem orbit {M} (m : M ∈ ordinary F) (n : M ≠ 0) :
    scalarOrbit (1:Matrix D D ℂ)=scalarOrbit M := by
  obtain ⟨a,l⟩ := scalar F h m
  exact scalarOrbit_eq_iff.mpr ⟨a,fun p => n (by rw [← l,p,zero_smul]),l⟩

theorem table : Table F={scalarOrbit 0,scalarOrbit 1} := by
  apply congrArg (insert (scalarOrbit 0))
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨1,⟨(ordinaryMonoid F).one_mem,one_ne_zero⟩,rfl⟩,?_⟩
  rintro _ ⟨M,⟨m,n⟩,rfl⟩
  exact (orbit F h m n).symm

theorem row : InRow F .F0 := by
  refine And.intro ((Set.finite_singleton (scalarOrbit (1:Matrix D D ℂ))).subset ?_) ?_
  · rintro _ ⟨M,m,rfl⟩
    exact (orbit F h m.1 (mem_invertibleOrdinary_iff.mp m).2.ne_zero).symm
  intro M m
  obtain ⟨a,l⟩ := scalar F h m
  rw [← l,← Rows.one_wire_boundary]
  have z : Interpolation.tab (1:Matrix D D ℂ) ∈
      Interpolation.cone (Interpolation.tab '' (Rows.units (ordinaryMonoid F) : Set _)) :=
    Rows.include_unit ((Rows.units _).one_mem)
  exact Interpolation.cone_smul z a

end Holant.Framework.Signs
