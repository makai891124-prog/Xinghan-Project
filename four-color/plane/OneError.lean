import OppositePair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {A : Reduction.Graph V} {x i a b : V} {f : V → Hue}

def soleAt (A : Reduction.Graph V) (x i : V) (f : V → Hue) :=
  ∀ j, A.edge x j → f j = f i → j = i

def flank (A : Reduction.Graph V) (x i a b : V) (f : V → Hue) :=
  soleAt A x i f ∧ f a = f b

def singleError (A : Reduction.Graph V) (x i : V) (g : V → Hue) :=
  A.edge x i ∧ g x = g i ∧
    ∀ v w, A.edge v w → g v = g w → (v = x ∧ w = i) ∨ (v = i ∧ w = x)

lemma one_edge (e : A.edge x i) (h : Fixed.Good A x f)
    (p : soleAt A x i f) : singleError A x i (resetAt f x (f i)) := by
  have n := (undirected_graph A).diff _ _ e
  refine ⟨e,by rw [resetAt,resetAt,ite_eq_left rfl,ite_eq_right n.symm],?_⟩
  intro v w t q
  have d := (undirected_graph A).diff _ _ t
  by_cases a : v = x
  · subst v
    rw [resetAt,resetAt,ite_eq_left rfl,ite_eq_right d.symm] at q
    exact Or.inl ⟨rfl,p _ t q.symm⟩
  by_cases b : w = x
  · subst w
    rw [resetAt,resetAt,ite_eq_right a,ite_eq_left rfl] at q
    exact Or.inr ⟨p _ (A.symm t) q,rfl⟩
  rw [resetAt,resetAt,ite_eq_right a,ite_eq_right b] at q
  exact False.elim (h v w ⟨t,a,b⟩ q)

def passBlank (x i : V) (f : V → Hue) : V → Hue := f ∘ Equiv.swap x i

lemma reverse_blank (x i : V) (f : V → Hue) :
    passBlank i x (passBlank x i f) = f := by
  funext j
  simp only [passBlank,comp_apply,Equiv.swap_comm i x,Equiv.swap_apply_self]

lemma same_error (n : x ≠ i) (f : V → Hue) :
    resetAt (passBlank x i f) i (passBlank x i f x) = resetAt f x (f i) := by
  funext j
  by_cases l : j = x
  · subst j
    simp [resetAt,passBlank,n]
  by_cases r : j = i
  · subst j
    simp [resetAt,passBlank,Ne.symm n]
  simp only [resetAt,ite_eq_right l,ite_eq_right r,passBlank,comp_apply,
    Equiv.swap_apply_of_ne_of_ne l r]

lemma pass_good (e : A.edge x i) (h : Fixed.Good A x f) (p : soleAt A x i f) :
    Fixed.Good A i (passBlank x i f) ∧ soleAt A i x (passBlank x i f) := by
  have n := (undirected_graph A).diff _ _ e
  have hit := one_edge e h p
  rw [←same_error n] at hit
  obtain ⟨_,same,only⟩ := hit
  constructor
  · rintro v w ⟨a,b,c⟩ eq
    have q := only v w a (by rw [resetAt,resetAt,ite_eq_right b,ite_eq_right c];exact eq)
    exact q.elim (fun t => c t.2) (fun t => b t.1)
  · intro j a b
    have d := (undirected_graph A).diff _ _ a
    have q := only i j a (by rw [resetAt,resetAt,ite_eq_left rfl,ite_eq_right d.symm]; exact b.symm)
    exact (q.resolve_left (fun t => n t.1.symm)).2

end Xinghan.Plane
