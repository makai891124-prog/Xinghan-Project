import Tolls

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


def tight (i j : Fifth) : Prop :=
  (i ≠ 0 ∧ j.val = i.val + 1) ∨ (i = 4 ∧ j = 1)

inductive Direct (G : Hypermap D) (c : D → Fifth) : D → D → Prop
  | cross (x : D) : tight (c x) (c (G.edge x)) → Direct G c x (G.edge x)
  | turn (x : D) : Direct G c x (G.face x)
  | back (x : D) : Direct G c (G.face x) x

/-- The two ends are darts at faces carrying zero. In between, a path uses
    successive positive labels 1, 2, 3, 4, 1, ... . -/
def Passage (G : Hypermap D) (c : D → Fifth) (x y : D) : Prop :=
  c x = 0 ∧ c y = 0 ∧ c (G.edge x) = 1 ∧ c (G.edge y) = 4 ∧
    connect (Direct G c) (G.edge x) (G.edge y)

def IntoSet (G : Hypermap D) (c : D → Fifth) (U : D → Prop) (z : D) : Prop :=
  ∃ x, U x ∧ c x = 0 ∧ c (G.edge x) = 1 ∧ connect (Direct G c) (G.edge x) z

variable {c : D → Fifth} {U : D → Prop} {x y : D}

lemma into_step (a : IntoSet G c U x) (b : Direct G c x y) : IntoSet G c U y := by
  obtain ⟨z,hz,hc,he,p⟩ := a
  exact ⟨z,hz,hc,he,connect_trans p (connect_of_rel b)⟩

lemma into_face (G : Hypermap D) (c : D → Fifth) (U : D → Prop) (x : D) :
    IntoSet G c U (G.face x) ↔ IntoSet G c U x :=
  ⟨fun e => into_step e (.back _),fun e => into_step e (.turn _)⟩

lemma at_one (a : U x) (b : c x = 0) (e : c (G.edge x) = 1) :
    IntoSet G c U (G.edge x) := ⟨x,a,b,e,connect_refl _⟩

lemma not_at_four (ban : ∀ x y, U x → U y → ¬Passage G c x y)
    (a : U x) (b : c x = 0) (e : c (G.edge x) = 4) :
    ¬IntoSet G c U (G.edge x) := by
  rintro ⟨y,hy,by0,ey,p⟩
  exact ban y x hy a ⟨by0,b,ey,e,p⟩

def trimmed (i : Fifth) (b : Bool) : ℤ :=
  if i = 0 then 0 else if b then i.val else (i.val : ℤ) - 1

lemma rising_rule : ∀ (i j : Fifth) (s t : Bool),
    i.val < j.val → (i = 0 → j = 1 → t = true) → (i = 0 → j = 4 → t = false) →
    (tight i j → s = true → t = true) → (tight j i → t = true → s = true) →
    1 ≤ trimmed j t - trimmed i s ∧ trimmed j t - trimmed i s ≤ 3 := by
  unfold trimmed tight
  decide

theorem no_pass_minty [Finite D] (h : G.Plain) (hc : Five G c)
    (ban : ∀ x y, ¬Passage G c x y) : Nonpositive (minty G c) := by
  let U : D → Prop := fun _ => True
  refine (minty_iff h hc).mpr
    ⟨fun x => trimmed (c x) (decide (IntoSet G c U x)),?_,?_⟩
  · intro x
    simp only [hc.same,into_face]
  · intro x hx
    refine rising_rule _ _ _ _ hx (fun a b => decide_eq_true (at_one (U:=U) trivial a b))
      (fun a b => decide_eq_false (not_at_four (U:=U) (fun i j _ _ => ban i j) trivial a b))
      (fun e t => decide_eq_true (into_step (of_decide_eq_true t) (.cross _ e))) ?_
    intro e t
    apply decide_eq_true
    have p := of_decide_eq_true t
    have a : tight (c (G.edge x)) (c (G.edge (G.edge x))) := by rwa [G.plain_eq h]
    have q := into_step p (.cross _ a)
    rwa [G.plain_eq h] at q

end Xinghan.Plane
