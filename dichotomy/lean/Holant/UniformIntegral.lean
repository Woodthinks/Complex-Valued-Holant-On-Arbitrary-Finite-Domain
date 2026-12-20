import Holant.UniformMachine

/-! The fixed integer denominator used for exact reconstruction preserves
the lifting promise. No restriction on the nonzero residue of that
denominator is needed in the lifting argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Channel.Filtration Descent Integral Many.Restart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} (T : Integral.Model F) {K : Type} [Field K]
  {p : ℕ} [CharP K p] (ρ : AdjoinRoot T.poly →+* K) (G : Instance F)

theorem admissible_integral (R : Many.Representative G) (h : R.val ≠ 0 → R.Matched) :
    Admissible G p (entries T ρ G) := by
  obtain ⟨L,field,alg,char,j,v,b,hι,hφ⟩ := prolong (specialize T.α) (specialize_inj T) ρ p
  let X : Physical.Input v.A D (ports G) := fun w a => b (T.table (G.graph.label w) a)
  have he (w : Fin G.vertices) (a : ports G w → D) :
      (X w a : ℂ) = (T.denom : ℂ) * F.table (G.graph.label w) a :=
    (RingHom.congr_fun hι _).trans (T.scale _ _)
  apply admissible_of_lift j v X _ (fun w a => RingHom.congr_fun hφ (T.table (G.graph.label w) a))
  · have hx : Many.Local.tensor (Many.ends G) (complexify v X) =
        scale T G • Many.network G := by
      have eq : v.A.subtype ∘ bundle v (Many.ends G) X =
          Packed.ofOperator (scale T G • Many.network G) := by
        rw [← integral_complex]
        funext x
        have eb : bundle v (Many.ends G) X x = b (integral T G x) := by
          simp only [bundle,X,integral,map_prod]
        exact (congrArg v.A.subtype eb).trans (RingHom.congr_fun hι _)
      rw [bundle_generic,← Packed.ofOperator_tensor] at eq
      ext x y
      exact congrFun eq (Many.separate (x,y))
    unfold PassesLift
    rw [hx]
    by_cases live : R.val ≠ 0
    · obtain ⟨U,lim,_,phys⟩ := ((Has.generator R.val).scalar (scale T G)).balanced
        (R.matched_iff.mp (h live))
      exact ⟨U,limit_trans (scaled_limit T G R) lim,fun _ => phys⟩
    · refine ⟨_,scaled_limit T G R,fun nz => ?_⟩
      exact False.elim (nz (by rw [not_not.mp live,smul_zero]))
  · intro w a
    rw [he]
    refine (isAlgebraic_intCast T.denom).mul ?_
    exact IsAlgebraic.algHom (Coordinates.subfield F).val (Algebra.IsAlgebraic.isAlgebraic
      (⟨F.table (G.graph.label w) a, Coordinates.table_mem F _ a⟩ : Coordinates.subfield F))

theorem admissible_of_language (h : Many.MatchedOnCovers F) :
    Admissible G p (entries T ρ G) := by
  obtain ⟨R⟩ := Many.representative_exists G
  exact admissible_integral T ρ G R (h G R)

omit [Nonempty D] [DecidableEq D] in
theorem encode_size {k q : ℕ} (a : K ≃ Fin q) (H : Instance (shape D k))
    (t : Physical.Input K D (ports H)) :
    H.vertices + q ≤ (encode a H t).length := by
  have sz := Encoding.size_le H
  simp only [Diagram.size] at sz
  simp only [encode,word,fieldWord,Encoding.push_length,Encoding.unary,List.length_replicate]
  omega

end Holant.Oracle.Modular.UniformResidue
