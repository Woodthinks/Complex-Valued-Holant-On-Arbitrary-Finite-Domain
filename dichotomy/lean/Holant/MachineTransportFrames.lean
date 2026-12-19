import Holant.MachineTransportCatalogue
import Holant.MachineChartSearch

/-! Extract paired tensor frames for the computed simple components
using equations over the same search field as the matrix units. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Pieces.Located
open Matrix
open scoped Classical

variable {X A : Type} [Fintype A] [DecidableEq A]
  {K : X → Type} [∀ x, Field (K x)] {enc : X → Word} {e : Index K}
  {d : ℕ} {Q : ∀ x, Matrix (A × A) (A × A) (K x)}
  (s : Located enc e Q d)

abbrev stratum (j : Shape d) := {x // s.shape x = j}

structure TensorFrames where
  left : ∀ (j : Shape d) (i : j.Block) (x : s.stratum j), Matrix A (j.Axis i × Fin (j.multiplicity i)) (K x.val)
  right : ∀ (j : Shape d) (i : j.Block) (x : s.stratum j), Matrix (j.Axis i × Fin (j.multiplicity i)) A (K x.val)
  part : ∀ (j : Shape d) (i : j.Block) (x : s.stratum j), j.Axis i × j.Axis i → Matrix (j.Axis i) (j.Axis i) (K x.val)
  read_left : ∀ j i, MatRead (fun x : s.stratum j => enc x.val) (e.pull Subtype.val) (left j i)
  read_right : ∀ j i, MatRead (fun x : s.stratum j => enc x.val) (e.pull Subtype.val) (right j i)
  read_part : ∀ j i a, MatRead (fun x : s.stratum j => enc x.val) (e.pull Subtype.val) (fun x => part j i x a)
  frame : ∀ j i x, Frame (block (s.table j x) i) (fun t => s.table j x i t.1 t.2)
    (left j i x) (right j i x) (part j i x)

theorem search_frames (ops : e.RingOps false (fun _ => True) enc)
    (hd : d = Fintype.card A) (p : X → ℕ) [∀ x, CharP (K x) (p x)]
    (hp : ∀ x, d < p x) : Nonempty s.TensorFrames := by
  have each (j : Shape d) (i : j.Block) :
      ∃ (U : ∀ x : s.stratum j, Matrix A (j.Axis i × Fin (j.multiplicity i)) (K x.val))
        (V : ∀ x : s.stratum j, Matrix (j.Axis i × Fin (j.multiplicity i)) A (K x.val))
        (W : ∀ x : s.stratum j, j.Axis i × j.Axis i → Matrix (j.Axis i) (j.Axis i) (K x.val)),
        MatRead (fun x : s.stratum j => enc x.val) (e.pull Subtype.val) U ∧
        MatRead (fun x : s.stratum j => enc x.val) (e.pull Subtype.val) V ∧
        (∀ a, MatRead (fun x : s.stratum j => enc x.val) (e.pull Subtype.val) (fun x => W x a)) ∧
        ∀ x, Frame (block (s.table j x) i) (fun t => s.table j x i t.1 t.2) (U x) (V x) (W x) := by
    let g := ops.read (fun x : s.stratum j => x.val) (.identity _)
    let S := Frame.equations (j.Axis i) (Fin (j.multiplicity i)) A (j.Axis i × j.Axis i)
    let P (x : s.stratum j) := block (s.table j x) i
    let F (x : s.stratum j) (t : j.Axis i × j.Axis i) := s.table j x i t.1 t.2
    have hP : MatRead (fun x : s.stratum j => enc x.val) (e.pull Subtype.val) P :=
      MatRead.sum g (fun a => s.read_table j i a a)
    have ha : Read (fun x : s.stratum j => enc x.val) (e.pull Subtype.val)
        (fun x => Frame.data (P x) (F x)) := by
      rintro ⟨_|t,a,b⟩
      · exact hP a b
      · exact s.read_table j i t.1 t.2 a b
    have hex (x : s.stratum j) : ∃ z, S.Holds (Frame.data (P x) (F x)) z := by
      by_cases h : Nonempty (j.Axis i)
      · obtain ⟨a⟩ := h
        have hm : j.multiplicity i ≤ Fintype.card A := hd ▸ Nat.le_of_lt_succ (j.2 i).2.isLt
        obtain ⟨U,V,hF⟩ := tensor_frame_of_multiplicity (hd ▸ hp x.val) (s.ready j x).1 i a hm
        exact ⟨_,Frame.witness hF⟩
      · let _ := not_nonempty_iff.mp h
        have hF : Frame (P x) (F x) (0 : Matrix A (j.Axis i × Fin (j.multiplicity i)) (K x.val)) 0 0 := by
          constructor
          · simp [P,block]
          · ext a b
            exact isEmptyElim a.1
          · exact fun a => isEmptyElim a.1
        exact ⟨_,Frame.witness hF⟩
    obtain ⟨z,hz,hz'⟩ := S.select g ha hex
    exact ⟨fun x => Frame.left (z x),fun x => Frame.right (z x),fun x => Frame.part (z x),
      fun a b => hz (.inl (a,b)),fun a b => hz (.inr (.inl (a,b))),
      fun t a b => hz (.inr (.inr (t,a,b))),fun x => Frame.realizes.mp (hz' x)⟩
  choose U V W hl hr hw hf using each
  exact ⟨⟨U,V,W,hl,hr,hw,hf⟩⟩

end Holant.Oracle.Chart.Pieces.Located
