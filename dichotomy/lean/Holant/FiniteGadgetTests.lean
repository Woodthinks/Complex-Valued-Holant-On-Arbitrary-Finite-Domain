import Holant.Regular

/-! At a fixed alphabet format, finitely many ordinary gadgets suffice for
recognition once the passing bouquet locus is complex algebraic. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Directed

open Interpolation

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Coordinates for all tables at one fixed list of arities. -/
abbrev FormatCoordinates (F : Alphabet D) :=
  (i : Fin F.count) × (Fin (F.arity i) → D)

def formatWeight (F : Alphabet D) (x : FormatCoordinates F → ℂ) :
    (i : F.Label) → (Fin (F.degree i) → D) → ℂ
  | none, v => if v (0 : Fin 2) = v (1 : Fin 2) then 1 else 0
  | some i, v => x ⟨i, v⟩

def formatGadgetValue (F : Alphabet D) (G : Gadget F)
    (x : FormatCoordinates F → ℂ) : Four D :=
  G.graph.eval (formatWeight F x)

private def formatWeightPolynomial (F : Alphabet D) :
    (i : F.Label) → (Fin (F.degree i) → D) → MvPolynomial (FormatCoordinates F) ℂ
  | none, v => if v (0 : Fin 2) = v (1 : Fin 2) then 1 else 0
  | some i, v => MvPolynomial.X ⟨i,v⟩

omit [Fintype D] in
private theorem eval_formatWeightPolynomial (F : Alphabet D) (x : FormatCoordinates F → ℂ)
    (i : F.Label) (v : Fin (F.degree i) → D) :
    MvPolynomial.eval x (formatWeightPolynomial F i v) = formatWeight F x i v := by
  cases i with
  | none => by_cases h : v (0 : Fin 2) = v (1 : Fin 2) <;>
      simp [formatWeightPolynomial, formatWeight, h]
  | some i => simp [formatWeightPolynomial, formatWeight]

private theorem formatGadgetValue_regular (F : Alphabet D) (G : Gadget F) (j : Port → D) :
    Regular (fun x => formatGadgetValue F G x j) := by
  refine ⟨G.graph.eval (formatWeightPolynomial F) j, fun x => ?_⟩
  simp only [Wiring.eval, Wiring.term, formatGadgetValue, map_sum, map_prod, eval_formatWeightPolynomial]

theorem finite_gadget_tests_of_bouquet_hull (F : Alphabet D)
    (hclosed : hull {T : Four D | PassesBase T} = {T | PassesBase T}) :
    ∃ S : Finset (Gadget F), ∀ x : FormatCoordinates F → ℂ,
      (∀ G ∈ S, PassesBase (formatGadgetValue F G x)) ↔
        ∀ G : Gadget F, PassesBase (formatGadgetValue F G x) := by
  classical
  let tests := Gadget F × {p : MvPolynomial (Port → D) ℂ |
    ∀ T : Four D, PassesBase T → MvPolynomial.eval T p = 0}
  have hreg (t : tests) : Regular (fun x => MvPolynomial.eval (formatGadgetValue F t.1 x) t.2.val) :=
    Regular.eval (formatGadgetValue_regular F t.1) t.2.val
  choose p hp using hreg
  obtain ⟨s, hs⟩ := finite_zero_subfamily p
  refine ⟨s.image Prod.fst, fun x => ⟨fun h G => ?_, fun h G _ => h G⟩⟩
  have hh : ∀ t ∈ s, MvPolynomial.eval x (p t) = 0 := by
    intro t ht
    exact (hp t x).trans (t.2.property _ (h t.1 (Finset.mem_image_of_mem Prod.fst ht)))
  have hall := (hs (MvPolynomial.eval x)).mpr hh
  have hG : formatGadgetValue F G x ∈ hull {T : Four D | PassesBase T} := by
    intro q hq
    let t : tests := ⟨G, q, hq⟩
    exact (hp t x).symm.trans (hall t)
  exact (show formatGadgetValue F G x ∈ {T : Four D | PassesBase T} from hclosed ▸ hG)

theorem formatGadgetValue_entry (F : Alphabet D) (G : Gadget F) :
    formatGadgetValue F G (fun p => F.entry p.1 p.2) = G.eval := by
  have he : formatWeight F (fun p => F.entry p.1 p.2) = F.table := by
    funext i v
    cases i <;> rfl
  funext j
  change G.graph.eval (formatWeight F (fun p => F.entry p.1 p.2)) j = G.graph.eval F.table j
  rw [he]

theorem finite_passes_tests_of_bouquet_hull (F : Alphabet D)
    (hclosed : hull {T : Four D | PassesBase T} = {T | PassesBase T}) :
    ∃ S : Finset (Gadget F), Passes F ↔ ∀ G ∈ S, PassesBase G.eval := by
  obtain ⟨S, hS⟩ := finite_gadget_tests_of_bouquet_hull F hclosed
  exact ⟨S, by
    simpa only [formatGadgetValue_entry, Passes] using (hS (fun p => F.entry p.1 p.2)).symm⟩

end Holant.Directed
