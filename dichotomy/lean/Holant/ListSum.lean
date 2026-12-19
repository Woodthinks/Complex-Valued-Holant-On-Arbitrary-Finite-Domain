import Holant.ListBook

/-! Combining the row and column lists of a structured system. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Book
open Encoding
variable {A B : Type}

def union (a : Book A) (b : Book B) : Book (A ⊕ B) where
  name := Sum.elim (fun i => false :: a.name i) (fun j => true :: b.name j)
  inj := by
    rintro (i|j) (k|l) h <;> simp [a.inj.eq_iff,b.inj.eq_iff] at h ⊢ <;> exact h
  entries := (a.entries.map Sum.inl) ++ b.entries.map Sum.inr
  nodup := by
    refine List.nodup_append.mpr ⟨a.nodup.map Sum.inl_injective,b.nodup.map Sum.inr_injective,?_⟩
    intro u hu v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    simp
  complete := by rintro (i|j) <;> simp [a.complete,b.complete]

def sigma {P : A → Type} (a : Book A) (b : ∀ i, Book (P i)) : Book (Σ i, P i) where
  name p := push (a.name p.1) ((b p.1).name p.2)
  inj := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    obtain ⟨h,g⟩ := push_eq.mp h
    obtain rfl := a.inj h
    exact congrArg (Sigma.mk i) ((b i).inj g)
  entries := a.entries.flatMap (fun i => (b i).entries.map (Sigma.mk i))
  nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => (b i).nodup.map
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2),?_⟩
    apply a.nodup.pairwise_of_forall_ne
    intro i _ j _ hn x hi hj
    obtain ⟨_,_,e⟩ := List.mem_map.mp hi
    obtain ⟨_,_,f⟩ := List.mem_map.mp hj
    exact hn (Sigma.mk.inj (e.trans f.symm)).1
  complete := by
    rintro ⟨i,j⟩
    exact List.mem_flatMap.mpr ⟨i,a.complete _,List.mem_map.mpr ⟨j,(b i).complete _,rfl⟩⟩

def prod (a : Book A) (b : Book B) : Book (A × B) :=
  (sigma a (fun _ => b)).transport
    ⟨fun t => (t.1,t.2),fun t => ⟨t.1,t.2⟩,fun _ => rfl,fun _ => rfl⟩

variable {X : Type} {enc : X → Word} {U V : X → Type}
  {a : ∀ x, Book (U x)} {b : ∀ x, Book (V x)}

theorem list_union (h : Listable enc a) (k : Listable enc b) :
    Listable enc (fun x => union (a x) (b x)) := by
  refine Tape.append (h.map (f := fun _ => Sum.inl) ?_) (k.map (f := fun _ => Sum.inr) ?_)
  · intro Y code r t _ ht
    exact (Builds.const _ [false]).append ht.build
  intro Y code r t _ ht
  exact (Builds.const _ [true]).append ht.build

theorem list_sigma {P : ∀ x, U x → Type} {l : ∀ x i, Book (P x i)}
    (h : Listable enc a)
    (k : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) v →
      Listable code (fun y => l (r y) (v y))) :
    Listable enc (fun x => sigma (a x) (l x)) := by
  apply h.flatMap (f := fun x i => (l x i).entries.map (Sigma.mk i))
  intro Y code r t hr ht
  apply (k r t hr ht).map (f := fun y => Sigma.mk (t y))
  intro Z source u v hu hv
  exact (ht.read u hu).build.field hv.build

theorem list_transport (h : Listable enc a) (e : ∀ x, U x ≃ V x) :
    Listable enc (fun x => (a x).transport (e x)) := by
  apply h.map (f := fun x => e x)
  intro Y code r t _ ht
  apply ht.build.congr
  intro y
  simp [transport]

theorem list_prod (h : Listable enc a) (k : Listable enc b) :
    Listable enc (fun x => prod (a x) (b x)) :=
  list_transport (list_sigma h (fun r _ hr _ => k.read r hr)) _

end Holant.Oracle.Book
