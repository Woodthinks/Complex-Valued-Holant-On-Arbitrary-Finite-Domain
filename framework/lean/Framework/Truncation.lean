import Framework.Systems

/-! Projection, its least section, the idempotent truncation operators, and reconstruction of the full system as their union. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace Holant.Framework.Systems


variable {D : Type} [Fintype D] [DecidableEq D]
variable {C E : System D} {h j : ℕ}

theorem monotone_level (u : h≤j) (C : System D) : P h C ≤ P j C :=
  minimal.mpr (le_trans (through_mono (C := C) le_rfl u) (subset _))

theorem monotone_system (h : ℕ) (d : C ≤ E) : P h C ≤ P h E :=
  minimal.mpr (le_trans (through_mono d (le_refl h)) (subset _))

theorem earlier (u : h≤j) (C : System D) : P h (P j C)=P h C := by
  refine le_antisymm (monotone_system _ (below _ _)) (section_le.mpr ?_)
  rw [recover]
  exact fun A _ _ k => ⟨k.1,subset (through j C) A _ ⟨le_trans k.1 u,k.2⟩⟩

theorem later (u : h≤j) (C : System D) : P j (P h C)=P h C := by
  refine le_antisymm (below _ _) ?_
  have e := earlier (le_refl h) C
  exact le_trans e.ge (monotone_level u _)

theorem compose (h j : ℕ) (C : System D) : P h (P j C)=P (min h j) C := by
  rcases le_total h j with m | m
  · rw [min_eq_left m,earlier m]
  rw [min_eq_right m,later m]

theorem union (C : System D) (A : Type) [Fintype A] :
    C.val A=⋃ h≥2, (P h C).val A := by
  ext f
  simp only [Set.mem_iUnion]
  exact ⟨fun p => ⟨_,le_max_left 2 (Fintype.card A),
    subset (through _ C) _ _ ⟨le_max_right _ _,p⟩⟩,by
    rintro ⟨h,_,p⟩; exact below h C A _ p⟩

theorem fixed_of_small (X : Data D) (b : ∀ (A : Type) [Fintype A],
    (X A).Nonempty → Fintype.card A ≤ h) : P h (generated X)=generated X :=
  le_antisymm (below _ _) (minimal.mpr (fun A _ f m =>
    subset (through _ _) A _ ⟨b A ⟨f,m⟩,subset X A _ m⟩))

theorem determined (fixed : P h C=C) (fix' : P h E=E) (t : through h C=through h E) : C=E :=
  fixed.symm.trans ((congrArg generated t).trans fix')

abbrev Fixed (D : Type) [Fintype D] [DecidableEq D] (h : ℕ) :=
  {C : System D // P h C=C}

def least (X : Set.range (through (D := D) h)) : Fixed D h :=
  ⟨generated X.val,by obtain ⟨Y,_,rfl⟩ := X; exact earlier le_rfl _⟩

theorem retract (X : Set.range (through (D := D) h)) : through h (least X).val=X.val := by
  obtain ⟨Y,_,rfl⟩ := X
  exact recover _ _

def iso (D : Type) [Fintype D] [DecidableEq D] (h : ℕ) :
    Set.range (through (D := D) h) ≃o Fixed D h where
  toFun := least
  invFun x := ⟨through h x.val,x.val,rfl⟩
  left_inv x := Subtype.ext (retract x)
  right_inv x := Subtype.ext x.property
  map_rel_iff' := by
    rintro ⟨_,C,rfl⟩ ⟨_,E,rfl⟩
    change P h C ≤ P h E ↔ through h C ≤ through h E
    rw [section_le,recover]

end Holant.Framework.Systems
