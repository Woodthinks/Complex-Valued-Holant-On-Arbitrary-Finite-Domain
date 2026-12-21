import Framework.MaskFactors

/-! A single exceptional vertex forces a nontrivial cut on every four-ended diagram. -/
set_option autoImplicit false
set_option maxHeartbeats 1010000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure BinaryFactors

variable {v e : ℕ} (G : Graph .triple v e (Fin 4))

def shift {i : Tag} (k : i=some 3) (x : Fin (ar .triple i) → K) : FourBits :=
  x ∘ Fin.cast (show 4=ar .triple i by subst i;rfl)

theorem at_mark {i : Tag} {a} (k : i=some 3) {x} (h : x ∈ layout a i) :
    shift k x ∈ matching a := by subst i;exact h

theorem at_site {i : Tag} {a} {x} (h : x ∈ layout a i)
    (m : ∀ k : i=some 3, Good (shift k x)) : allowed i x := by
  rcases i with _|i
  · exact h
  fin_cases i
  · exact h
  · exact h
  · exact straight h
  · exact m rfl

theorem at_joint {i : Tag} {a b z} {x y} (h : x ∈ layout a i) (l : y ∈ layout b i)
    (m : ∀ k : i=some 3, Good (joint z (shift k x) (shift k y))) : allowed i (joint z x y) := by
  have u {A : Type} (f g : A → K) {s t : A} (p : f s=f t) (q : g s=g t) :
      joint z f g s=joint z f g t := by simp only [joint,p,q]
  rcases i with _|i
  · exact u x y h l
  fin_cases i
  · exact u x y h l
  · exact u x y h l
  · exact ⟨u x y (straight h).1 (straight l).1,u x y (straight h).2 (straight l).2⟩
  · exact m rfl

theorem joint_port (a : K) (u w : Fin e → K) (x y : FourBits) (b : Fin v) :
    G.port (joint a u w) (joint a x y) b = joint a (G.port u x b) (G.port w y b) := by
  funext i
  have h (p : Fin e × Bool ⊕ Fin 4) :
      Sum.elim (fun t => joint a u w t.1) (joint a x y) p =
      if Sum.elim (fun t => u t.1) x p=a ∧ Sum.elim (fun t => w t.1) y p=a then 1 else 0 := by
    cases p <;> rfl
  exact h (G.pin ⟨b,i⟩)

theorem one_mask (p : (marked G).Nonempty) (q : (marked G).card ≤ 1) :
    ∃ y : FourBits, Proper y ∧ ∃ u, ∀ b, allowed (G.label b) (G.port u y b) := by
  obtain ⟨w,m⟩ := p
  have k : G.label w=some 3 := (Finset.mem_filter.mp m).2.2
  have unique (b) (h : G.label b=some 3) : b=w :=
    Finset.card_le_one.mp q _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,h⟩) _ m
  choose j n u h using fun i => through i G
  let x i b := G.port (u i) (bits {0,j i}) b
  let z i := shift k (x i w)
  have r i : z i ∈ matching i := at_mark k (h i w)
  by_cases s : ∃ i, Good (z i)
  · obtain ⟨i,t⟩ := s
    refine ⟨_,is_proper _ (n i),u i,fun b => at_site (h i b) (fun l => ?_)⟩
    obtain rfl := unique b l
    exact t
  push Not at s
  obtain ⟨a,b,l,o⟩ := twice (fun i => z i 0)
  refine ⟨_,joint_proper (z a 0) _ _ (n a) (n b),joint (z a 0) (u a) (u b),fun t => ?_⟩
  rw [joint_port]
  refine at_joint (h a t) (h b t) (fun d => ?_)
  obtain rfl := unique t d
  exact joint_good (r a) (r b) (s a) (s b) l o

theorem triple_T (r : Row) : InColumn (lang r .triple) .T := by
  refine And.intro (triple_witness r) ?_
  rintro ⟨T,b⟩
  rw [original T] at b
  by_cases p : (marked (graph T)).Nonempty
  · have k := single_mark r b.1 (by decide)
    obtain ⟨w,t,u,h⟩ := one_mask (graph T) p k
    have e := Switching.global (graph T) u w (data r .triple) (fun v => allowed_accept r _ (h v))
    exact b.2 _ t.1 t.2 (Switching.splits e)
  have a := small r (by decide : Kind.triple ≠ .hard) (Finset.not_nonempty_iff_eq_empty.mp p)
  exact a.not_indecomposable (by decide) b

end Holant.Framework.Examples
