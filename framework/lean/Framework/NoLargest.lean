import Framework.Incompatible

/-! The two algebraic languages lie in the same even binary fibre. Every common extension contains the mixed invertible matrix, so the fibre has no largest member. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Systems
open Matrix

abbrev first := Signs.exampleAt Bit false
abbrev second := motion.twist first

theorem first_even : EvenOnly (actual first) :=
  even_actual _ (fun _ => ⟨2,rfl⟩)

theorem second_even : EvenOnly (actual second) :=
  even_actual _ (fun _ => ⟨2,rfl⟩)

theorem identical : project (actual second)=project (actual first) :=
  Subtype.ext (motion.preserves first (scalar first (Signs.fixed _ _)))

theorem identity_only (M) : M ∈ binaries (actual first) ↔ ∃ c : ℂ, M=c • 1 := by
  refine ⟨scalar first (Signs.fixed _ _) M,?_⟩
  rintro ⟨c,rfl⟩
  exact (actual first).property.scale c (actual first).property.wire

theorem grows {C : System Bit} (p : actual first ≤ C) (q : actual second ≤ C) :
    conflict ∈ binaries C ∧ IsUnit conflict ∧ conflict ∉ binaries (actual first) := by
  have a : Signs.equality4 Bit ∈ C.val (Fin 4) :=
    (contains first C).mp p (0:Fin 1)
  have b : rotated ∈ C.val (Fin 4) :=
    (contains second C).mp q (0:Fin 1)
  exact ⟨mixed C a b,unit,fun g => by
    obtain ⟨c,t⟩ := (identity_only _).mp g
    exact nonscalar c t⟩

def fibre (C : System Bit) := EvenOnly C ∧ project C=project (actual first)

theorem no_largest : ¬∃ C : System Bit, fibre C ∧ ∀ E, fibre E → E≤C := by
  rintro ⟨C,⟨_,h⟩,m⟩
  obtain ⟨p,_,q⟩ := grows (m _ ⟨first_even,rfl⟩) (m _ ⟨second_even,identical⟩)
  exact q ((show binaries C=binaries (actual first) from congrArg Subtype.val h) ▸ p)

theorem no_common : ¬∃ C : System Bit, through 2 C=through 2 (actual first) ∧
    actual first ≤ C ∧ actual second ≤ C := by
  rintro ⟨C,h,p,q⟩
  obtain ⟨u,_,v⟩ := grows p q
  have w : toTable conflict ∈ through 2 C Bool := ⟨by simp,u⟩
  rw [h] at w
  exact v w.2

end Holant.Framework.Systems
