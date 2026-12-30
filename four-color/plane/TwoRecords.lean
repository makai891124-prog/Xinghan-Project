import Pentagon

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {A : Type} {f g : V → A} {x : V} {t : A}

/-- Moving vertex i to the second record forces the next vertex to
    move, precisely when its old colour would otherwise be repeated. -/
def Push (R : V → V → Prop) (x : V) (f g : V → A) (i j : V) : Prop :=
  omitAt R x i j ∧ g i = f j

def ThreadAt (R : V → V → Prop) (x : V) (f g : V → A) (t : A) : Prop :=
  ∃ i j, R x i ∧ f i = t ∧ R x j ∧ g j = t ∧ connect (Push R x f g) i j

def Follows (R : V → V → Prop) (x : V) (f g : V → A) (t : A) (j : V) : Prop :=
  ∃ i, R x i ∧ f i = t ∧ connect (Push R x f g) i j

def composeAt (R : V → V → Prop) (x : V) (f g : V → A) (t : A) (v : V) :=
  if Follows R x f g t v then g v else f v

theorem mix_valid (hr : Neighbours R) (hf : ProperOn (omitAt R x) f)
    (hg : ProperOn (omitAt R x) g) (t : A) :
    ProperOn (omitAt R x) (composeAt R x f g t) := by
  have step (i j : V) (hi : Follows R x f g t i) (e : Push R x f g i j) :
      Follows R x f g t j := by
    obtain ⟨k,n,a,q⟩ := hi
    exact ⟨k,n,a,connect_trans q (connect_of_rel e)⟩
  intro i j e
  unfold composeAt
  split <;> split
  · exact hg i j e
  · rename_i a b
    exact fun d => b (step i j a ⟨e,d⟩)
  · rename_i a b
    exact fun d => a (step j i b ⟨⟨e.2.1,e.1,hr.back _ _ e.2.2⟩,d.symm⟩)
  · exact hf i j e

lemma mix_absent (no : ¬ ThreadAt R x f g t) {j : V} (hj : R x j) :
    composeAt R x f g t j ≠ t := by
  unfold composeAt
  split
  next q =>
    obtain ⟨i,hi,a,s⟩ := q
    exact fun d => no ⟨i,j,hi,a,hj,d,s⟩
  next q => exact fun d => q ⟨j,hj,d,connect_refl _⟩

def UsesBoth (x : V) (f g p : V → A) : Prop :=
  ∀ i, i ≠ x → p i = f i ∨ p i = g i

theorem mix_forced {p : V → A} (hr : Neighbours R) (hp : ProperOn R p)
    (hu : UsesBoth x f g p) (h : p x = t) (e : ThreadAt R x f g t) : False := by
  have propagate {i j : V} (q : connect (Push R x f g) i j) (a : p i = g i) :
      p j = g j := by
    induction q with
    | refl => exact a
    | @tail v w _ s ih =>
      exact (hu w s.1.2.1).resolve_left
        (fun d => hp v w s.1.2.2 (ih.trans (s.2.trans d.symm)))
  obtain ⟨i,j,hi,d,hj,l,w⟩ := e
  have a := (hu i (hr.diff _ _ hi).symm).resolve_left (fun z => hp x i hi (h.trans (z.trans d).symm))
  exact hp x j hj (h.trans ((propagate w a).trans l).symm)

end Xinghan.Plane
