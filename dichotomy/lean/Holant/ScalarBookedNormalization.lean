import Holant.ScalarUniformNormalization

/-! Retain the finite book used for the phase correction. Its normalized
rows certify the registered and pure parts of the later arithmetic
evaluation in the same placement as the ordered scan. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus
open Channel.Filtration Descent Many.Restart Pauli
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Pauli.Sites.Scan
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ}

theorem of_booked_covers {n : ℕ} (hb : ∀ i : F.Label,F.degree i ≤ b) (hn : 0 < n)
    (hE : E.Finite) (frames : BookFrames F b n M J) (covers : BookCovers F b n M J E) :
    Nonempty (UniformNormalMenus F (BookedNormal (b := b) (M := M) (J := J) (E := E))) := by
  refine ⟨⟨b,hb,bookPalette D b M J,n,bookExclusions D b M J E,bookExclusions_finite D b M J hE,?_⟩⟩
  intro G live p hp k _ _ _ v hv cond arity X restart
  let _ : Nonempty (Fin G.vertices) := ⟨⟨0,live⟩⟩
  let hyp := cond hn le_rfl
  obtain ⟨s,chain,idle,nullary⟩ := restart.empiricalScan_ordered arity
    (graphScanPriority G b (Fintype.card D)) (graphScanPriority_earlier G b (Fintype.card D))
  obtain ⟨P,t,period,selected⟩ := frames G s
  obtain ⟨book⟩ := P.empirical_books t selected
  have card (i : ℕ) (hi : 0 < i) (hD : i ≤ Fintype.card D) : (i : k) ≠ 0 := by
    intro h
    exact (hD.trans_lt (max_lt_iff.mp hyp.bound).1).not_ge
      (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff k p i).mp h))
  have units := covers G hp v hv (fun u hu => hyp.extraUnits u (.inr hu)) card P t period selected book
  have avoid := fun u hu => hyp.extraUnits u (.inl (.inl hu))
  obtain ⟨a,t',ht,scale,palette⟩ := P.gauged_phase_palette_with_scale hp hv t (nullary t) period
    (bookEntries_finite D b M J) avoid book (P.book_factor hp hv t (nullary t) avoid book units)
    (fun u hu => hyp.extraUnits u (.inl (.inr hu)))
  let hpalette := fun w => (palette w).1
  obtain ⟨c,hc,product⟩ := restart.scales
  apply P.integral_menu_gauged a t' c hc product hpalette hp hv ht hn hyp
  let model : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
      (bookExclusions D b M J E)
      ((P.fittedWithGauge (some a) t' c hc product hpalette).entry hp hv hyp.admissible).answer :=
    { p := p
      prime := hp
      place := v
      rational := hv
      input := X
      restart := restart
      scan := s
      placement := P
      gauge := some a
      phase := t'
      scalar := c
      nonzero := hc
      product := product
      palette := hpalette
      period := n
      positive := hn
      periodic := ht
      conditions := hyp
      output := rfl }
  exact ⟨model,⟨chain,idle⟩,⟨⟨t,selected,period,book,units,scale,fun w => (palette w).2⟩⟩⟩

theorem exists_uniform_booked_normalization (F : Alphabet D) :
    ∃ (b n : ℕ) (M J R : FiniteForm.Menu) (hn : 0 < n),
      Nonempty (UniformNormalMenus F
        (BookedNormal (b := b) (M := M) (J := J) (E := coverExclusions D b M J R hn))) := by
  obtain ⟨b,n,M,J,R,hn,hb,frames,covers⟩ := exists_uniform_cover_data F
  exact ⟨b,n,M,J,R,hn,of_booked_covers hb hn (finite_coverExclusions D b M J R hn) frames covers⟩

end Holant.Oracle.Modular.UniformNormalMenus
