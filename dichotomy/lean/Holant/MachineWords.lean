import Holant.MachineControl

/-!
# Stack primitives on words

All temporary stacks are restored. The computed word is pushed in
front of an arbitrary suffix, which permits concatenation by sequencing.
-/

set_option autoImplicit false

namespace Holant.Oracle.Program
variable {ε : Bool} {A : Answer} {i j k : ℕ} {s : Store}

def emit (j : ℕ) : Word → Program ε
  | [] => skip
  | b :: x => (emit j x).seq (push j b)

theorem emit_run (j : ℕ) (x : Word) (s : Store) :
    (emit (ε := ε) j x).Run A s (s.put j (x ++ s j)) x.length := by
  induction x with
  | nil => simpa [emit] using run_skip (ε := ε) (A := A) s
  | cons b x ih =>
    have h := ih.seq (run_push _ j b)
    simpa [emit] using h

def erase (i : ℕ) : Program ε := loop i (fun _ => pop i)

theorem erase_aux (i : ℕ) (x : Word) (s : Store) :
    (erase (ε := ε) i).Run A (s.put i x) (s.put i []) (2*x.length + 1) := by
  induction x with
  | nil => exact loop_done _ _ Store.here
  | cons b x ih =>
    have h : (pop (ε := ε) i).Run A (s.put i (b::x)) (s.put i x) 1 := by
      simpa using (run_pop (ε := ε) (A := A) (s.put i (b::x)) i)
    rw [List.length_cons,show 2*(x.length + 1) + 1 = 1 + (1 + (2*x.length+1)) by omega]
    exact loop_more i _ (b := b) (by simp) h ih

theorem erase_run (i : ℕ) (s : Store) :
    (erase (ε := ε) i).Run A s (s.put i []) (2*(s i).length + 1) := by
  simpa using erase_aux (ε := ε) (A := A) i (s i) s

/-- Reverse one stack onto another. -/
def revTo (i j : ℕ) : Program ε := loop i (fun b => (pop i).seq (push j b))

theorem revTo_aux (h : i ≠ j) (x : Word) (s : Store) :
    (revTo (ε := ε) i j).Run A (s.put i x)
      ((s.put i []).put j (x.reverse ++ s j)) (3*x.length + 1) := by
  induction x generalizing s with
  | nil =>
    have h₀ : (s.put i []).put j (s j) = s.put i [] := by
      simpa [h.symm] using (@Store.same (s.put i []) j)
    rw [List.reverse_nil,List.nil_append,h₀]
    exact loop_done _ _ Store.here
  | cons b x ih =>
    have hp : ((pop (ε := ε) i).seq (push j b)).Run A (s.put i (b::x))
        ((s.put j (b::s j)).put i x) 2 := by
      have h₁ := (run_pop (ε := ε) (A := A) (s.put i (b::x)) i).seq (run_push _ j b)
      rw [Store.commute h.symm]
      simpa [h.symm] using h₁
    have ht := ih (s.put j (b::s j))
    rw [Store.commute h.symm (u := b::s j) (v := []),Store.put_put,Store.here] at ht
    rw [List.length_cons,List.reverse_cons,List.append_assoc,
      show 3 * (x.length + 1) + 1 = 1 + (2 + (3*x.length + 1)) by omega]
    exact loop_more i _ (b := b) (by simp) hp ht

theorem revTo_run (h : i ≠ j) (s : Store) :
    (revTo (ε := ε) i j).Run A s ((s.put i []).put j ((s i).reverse ++ s j))
      (3*(s i).length + 1) := by
  simpa using revTo_aux (ε := ε) (A := A) h (s i) s

/-- Produce a copy of the source and a bitwise substitution at the same time. -/
def scatter (k i j : ℕ) (f : Bool → Word) : Program ε :=
  loop k (fun b => ((pop k).seq (push i b)).seq (emit j (f b)))

theorem scatter_aux (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (f : Bool → Word) (x : Word) (s : Store) :
    (scatter (ε := ε) k i j f).Run A (s.put k x)
      (((s.put k []).put i (x.reverse ++ s i)).put j (x.reverse.flatMap f ++ s j))
      (3*x.length + (x.reverse.flatMap f).length + 1) := by
  induction x generalizing s with
  | nil =>
    have hi : (s.put k []).put i (s i) = s.put k [] := by
      simpa [hki.symm] using (@Store.same (s.put k []) i)
    have hj : (s.put k []).put j (s j) = s.put k [] := by
      simpa [hkj.symm] using (@Store.same (s.put k []) j)
    simp only [List.reverse_nil,List.nil_append,List.flatMap_nil,hi,hj]
    exact loop_done _ _ Store.here
  | cons b x ih =>
    let t := (s.put i (b::s i)).put j (f b ++ s j)
    have hp : (((pop (ε := ε) k).seq (push i b)).seq (emit j (f b))).Run A
        (s.put k (b::x)) (t.put k x) (2+(f b).length) := by
      have h₁ := ((run_pop (ε := ε) (A := A) (s.put k (b::x)) k).seq (run_push _ i b)).seq
        (emit_run j (f b) _)
      unfold t
      rw [Store.commute hkj.symm,Store.commute hki.symm]
      simpa [hki.symm,hkj.symm,hij.symm] using h₁
    have ht := ih t
    have hfinal : ((t.put k []).put i (x.reverse ++ t i)).put j
        (x.reverse.flatMap f ++ t j) =
        ((s.put k []).put i ((b::x).reverse ++ s i)).put j
          ((b::x).reverse.flatMap f ++ s j) := by
      funext a
      by_cases h₁ : a = j
      · simp [h₁,t,List.append_assoc]
      by_cases h₂ : a = i
      · simp [h₂,t,hij,List.append_assoc]
      by_cases h₃ : a = k <;> simp [h₁,h₂,h₃,t,hki,hkj]
    rw [hfinal] at ht
    have hlen : 3*(b::x).length + ((b::x).reverse.flatMap f).length + 1 =
        1 + (2 + (f b).length + (3*x.length+(x.reverse.flatMap f).length+1)) := by
      simp only [List.length_cons,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
        List.length_append]
      omega
    rw [hlen]
    exact loop_more k _ (b := b) (by simp) hp ht

/-- Substitute a fixed, possibly empty code word for each bit. Stack k
is temporarily occupied and is empty again on return. -/
def substitute (i j k : ℕ) (f : Bool → Word) : Program ε :=
  (revTo i k).seq (scatter k i j f)

theorem substitute_run (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (f : Bool → Word) (hk : s k = []) :
    (substitute (ε := ε) i j k f).Run A s (s.put j ((s i).flatMap f ++ s j))
      (6*(s i).length + ((s i).flatMap f).length + 2) := by
  have h₁ := revTo_run (ε := ε) (A := A) hki.symm s
  rw [hk,List.append_nil] at h₁
  have h₂ := scatter_aux (ε := ε) (A := A) hki hkj hij f (s i).reverse (s.put i [])
  have h₃ := h₁.seq h₂
  have he : (s.put i []).put k [] = s.put i [] := by
    simpa [hki,hk] using (@Store.same (s.put i []) k)
  simp only [he, Store.put_put, Store.here, Store.away hij.symm, List.reverse_reverse,
    List.length_reverse,List.append_nil,Store.same] at h₃
  rw [show 6*(s i).length + ((s i).flatMap f).length + 2 =
    3*(s i).length + 1 + (3*(s i).length + ((s i).flatMap f).length + 1) by omega]
  exact h₃

def copy (i j k : ℕ) : Program ε := substitute i j k (fun b => [b])

theorem copy_run (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hk : s k = []) :
    (copy (ε := ε) i j k).Run A s (s.put j (s i ++ s j)) (7*(s i).length + 2) := by
  have h := substitute_run (ε := ε) (A := A) hij hki hkj (fun b => [b]) hk
  have hflat : ∀ x : Word, x.flatMap (fun b => [b]) = x := by
    intro x
    induction x <;> simp_all
  rw [hflat,show 6*(s i).length + (s i).length + 2 = 7*(s i).length+2 by omega] at h
  exact h

end Holant.Oracle.Program

