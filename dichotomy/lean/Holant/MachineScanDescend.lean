import Holant.MachineScanImages

/-! A separator over an extension field descends by linear
retraction. The sector projector and the active support therefore
have coordinates in the working field. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix
variable {A B C J K L : Type} [Field K] [Field L] [Algebra K L] [Fintype A] [Fintype B]
  {F : Matrix A B K} {G : Matrix A C K} {P : Matrix A A K}
  {M : J → Matrix A B K} {Q : J → Matrix A A L}
local notation "ι" => (algebraMap K L)



theorem Align.up (h : Align F G P) :
    Align (F.map ι) (G.map ι) (P.map ι) := by
  obtain ⟨⟨V,e⟩,u⟩ := h
  exact ⟨⟨V.map ι,by rw [← Matrix.map_mul,e]⟩,by
    change (Pᵀ).map ι * G.map ι = _
    rw [← Matrix.map_mul,u]⟩

theorem Align.down {U : Matrix A A L} (h : Align (F.map ι) (G.map ι) U)
    (f : Module.Dual K L) (hf : f 1 = 1) : Align F G (U.map f) := by
  obtain ⟨⟨V,e⟩,u⟩ := h
  have q := congrArg (fun M : Matrix A C L => M.map f) u
  rw [Supported.pull_right,retract f hf] at q
  exact ⟨⟨V.map f,by rw [← Supported.pull_left,e]⟩,q⟩

theorem align_exists {U : Matrix A A L} (h : Range (F.map ι) U) [Fintype C]
    (k : Range (G.map ι) Uᵀ) : ∃ P, Align F G P := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  exact ⟨_,Align.down ⟨h.spans,k.acts⟩ f hf⟩

omit [Fintype B] in
theorem Separates.up {i j : J} (h : Separates M i j) :
    Separates (fun j => (M j).map ι) i j := by
  obtain ⟨U,e,h⟩ := h
  refine ⟨U.map ι,?_,?_⟩ <;> simp only [← Matrix.map_mul,e,h,Matrix.map_zero _ (map_zero _)]

omit [Fintype B] in
theorem Separates.down {i j : J} (h : Separates (fun j => (M j).map ι) i j) :
    Separates M i j := by
  obtain ⟨U,e,h⟩ := h
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  exact ⟨U.map f,by rw [← Supported.pull_right,e,retract f hf],
    by rw [← Supported.pull_right,h,Matrix.map_zero _ (map_zero _)]⟩

omit [Fintype B] in
theorem Rule.up {i : J} {N : Matrix A A K} (h : Rule M P i N) :
    Rule (fun j => (M j).map ι) (P.map ι) i (N.map ι) := by
  refine ⟨by rw [← Matrix.map_mul,h.1],by rw [← Matrix.map_mul,h.2.1],fun j g => ?_⟩
  rw [← Matrix.map_mul,h.2.2 j g.down,Matrix.map_zero _ (map_zero _)]

omit [Fintype B] in
theorem Rule.down {i : J} {N : Matrix A A L}
    (h : Rule (fun j => (M j).map ι) (P.map ι) i N)
    (f : Module.Dual K L) (hf : f 1 = 1) : Rule M P i (N.map f) := by
  refine ⟨by rw [← Supported.pull_right,h.1],
    by rw [← Supported.pull_right,h.2.1,retract f hf],fun j g => ?_⟩
  rw [← Supported.pull_right,h.2.2 j g.up,Matrix.map_zero _ (map_zero _)]

theorem Scan.exists (h : Scan (fun j => (M j).map ι) (P.map ι) Q) (i : J) :
    ∃ N, Rule M P i N := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := L))
  exact ⟨_,(h.rule i).down f hf⟩

end Holant.Oracle.Chart.Images
