import Holant.SixTangent

/-! A finite list of all diagonal torus directions in a fixed dimension,
including every labelling of a smaller active support. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Gauge Channel.Corners Channel.Mixing Interpolation Matrix Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {S : Set (Op I)}
    {U : Rot I} {p : I → ℂ} {x : I → ℝ}

def kernels (J : Set (Equations I)) : Set (I → ℝ) :=
  {x | ∃ E ∈ J, matrix E ℝ x = 0}

theorem Admits.kernels_eq (h : Admits S) (U : Rot I) :
    ∃ J, (toral S U : Set (I → ℝ)) = kernels J := by
  let J := {E : Equations I | ∀ x, matrix E ℝ x = 0 → x ∈ toral S U}
  refine ⟨J,Set.ext fun y => ⟨?_,?_⟩⟩
  · intro hy
    obtain ⟨s,hs⟩ := separates (score y)
    let p := circle ∘ (s • y)
    refine ⟨collisions p,fun _ => h.direction
      (h.turn ((toral S U).smul_mem s hy)) (fun _ => circle_ne _),?_⟩
    funext e
    change score y e.val.1 - score y e.val.2 = 0
    apply sub_eq_zero.mpr
    apply hs
    have he : rate p e.val.1 = rate p e.val.2 := e.property
    simpa only [p,rate_circle,score_scale] using he
  · rintro ⟨E,hE,hy⟩
    exact hE y hy

variable (D : Type) [Fintype D]

def lists (d : ℕ) : Set (Set (D → ℝ)) :=
  ⋃ n : Fin (d+1), ⋃ a : Fin n.val → D, Set.range
    (fun J : Set (Equations (Fin n.val)) => {x : D → ℝ | x ∘ a ∈ kernels J})

def menu (d : ℕ) : Set (Submodule ℝ (D → ℝ)) :=
  {R | (R : Set (D → ℝ)) ∈ lists D d}

theorem finite_menu (d : ℕ) : (menu D d).Finite := by
  have hf : (lists D d).Finite :=
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_range _
  exact hf.preimage (f := fun R : Submodule ℝ (D → ℝ) => (R : Set (D → ℝ)))
    (fun x _ y _ h => SetLike.coe_injective h)

omit [Fintype D] in
theorem occurs {j d : ℕ} {R : Set (Op (Fin j))} (h : Admits R) (hj : j ≤ d)
    (Q : Rot (Fin j)) (a : Fin j → D) (L : Submodule ℝ (D → ℝ))
    (hl : ∀ x, x ∈ L ↔ x ∘ a ∈ toral R Q) : L ∈ menu D d := by
  obtain ⟨J,hJ⟩ := h.kernels_eq Q
  refine Set.mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, Set.mem_iUnion.mpr ⟨a,J,?_⟩⟩
  change {x : D → ℝ | x ∘ a ∈ kernels J} = (L : Set (D → ℝ))
  rw [← hJ]
  exact Set.ext fun x => (hl x).symm

end Holant.Six
