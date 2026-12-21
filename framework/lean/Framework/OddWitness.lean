import Framework.OddClosing
import Framework.ActualSystems

/-! Full binary matrix span gives a nonzero ordinary unary for every nonzero odd input, independently of any inversion or rank assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Caps
open Structure Systems Matrix

variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

def tableMap : Matrix D D ℂ →ₗ[ℂ] Spaces.Table D Bool where
  toFun := toTable
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem table_image :
    (Submodule.span ℂ (ordinary F)).map tableMap=Spaces.on F Bool := by
  rw [Submodule.map_span,Spaces.on]
  apply congrArg (Submodule.span ℂ)
  ext f
  constructor
  · rintro ⟨_,⟨G,rfl⟩,rfl⟩
    exact ⟨G,(table_eq G.eval).symm⟩
  rintro ⟨G,rfl⟩
  exact ⟨_,⟨G,rfl⟩,table_eq G.eval⟩

theorem full_span : Submodule.span ℂ (ordinary F)=⊤ → Spaces.on F Bool=⊤ := by
  intro h
  rw [← table_image,h]
  exact top_unique fun f _ => ⟨_,Submodule.mem_top,table_eq f⟩

theorem ordinary_unary (i : Fin F.count) (s : Odd (F.arity i)) (u : F.entry i≠0)
    (h : Submodule.span ℂ (ordinary F)=⊤) :
    ∃ H : Diagram F Unit, H.eval≠0 := by
  obtain ⟨n,k⟩ := s
  let p : Fin (F.arity i) ≃ (Fin n × Bool) ⊕ Unit := Fintype.equivOfCardEq (by simp [k,mul_comm])
  exact odd_input i p u (full_span F h)

end Holant.Framework.Caps
