import Holant.BouquetPhysicalBase
import Holant.ChannelTestChoi

/-! The positive Choi matrix of an ordinary test is available in the
balanced bouquet cone, so the physical and ordinary criteria agree. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Bouquet
open Channel Cook.Directed Pauli

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {T : Four D}

theorem ordinary_of_physical (hb : Directed.Balanced T)
    (H : Physical (Cook.Directed.start T)) : Directed.Ordinary T := by
  intro a b c G X Y Z _ _ _ u v w
  obtain ⟨P,Q,hM⟩ := Channel.test_choi hb G u v w
  have h := H.positive P Q hM
  exact (passes_choi_iff _).mp (Six.Rules.passes_of_positive h (choi_pos _))

theorem ordinary_iff_physical (hb : Directed.Balanced T) :
    Directed.Ordinary T ↔ Physical (Cook.Directed.start T) :=
  ⟨physical_of_ordinary hb,ordinary_of_physical hb⟩

theorem passesBase_iff_physicalBase : Directed.PassesBase T ↔ PhysicalBase T := by
  refine ⟨physicalBase_of_passesBase,?_⟩
  rintro ⟨U,hU,hv,hP⟩
  apply (Invariant.passes_of_values hv).mp
  apply (Directed.passes_iff_at (Gauge.mem_closure U) hU).mpr
  exact hP.imp_right (ordinary_of_physical hU)

theorem passesBase_iff_physical_at {U : Four D} (hb : Directed.Balanced U)
    (hv : ∀ c : Cover, c.value U = c.value T) :
    Directed.PassesBase T ↔ U = 0 ∨ Physical (Cook.Directed.start U) := by
  rw [← Invariant.passes_of_values hv, Directed.passes_iff_at (Gauge.mem_closure U) hb,
    ordinary_iff_physical hb]

end Holant.Bouquet
