import ThirteenAdZero

/-! 一张逐点平衡的有限有向边表，按原来方向拆成闭走法。允许反复使用顶点。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Ten (Edge)

variable {V : Type} {a b u z : V} {es ts : List (Edge V)}

def EndBalance (es : List (Edge V)) (a b : V) :=
  ∀ φ : V → Int, lineSum (fun i h => φ h - φ i) es = φ b - φ a

theorem EndBalance.depart (h : EndBalance es a b) (ne : a ≠ b) :
    ∃ d l, es.Perm ((a,d)::l) := by
  apply byContradiction
  intro no
  let f := fun t => unitOf (t = a)
  have never (i d : V) (m : (i,d) ∈ es) : i ≠ a := by
    rintro rfl
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
    exact no ⟨_,_,List.perm_middle⟩
  have bound (xs : List (Edge V)) (sub : xs ⊆ es) :
      0 ≤ lineSum (fun i d => f d - f i) xs := by
    induction xs with
    | nil => simp [lineSum]
    | cons x xs ih =>
      obtain ⟨i,d⟩ := x
      have y := never i d (sub List.mem_cons_self)
      have rest := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [line_cons]
      have t : f i = 0 := by simp [f,unitOf,y]
      have k : 0 ≤ f d := by unfold f unitOf; split <;> omega
      omega
  have p := bound es (fun _ m => m)
  rw [h f] at p
  simp [f,unitOf,Ne.symm ne] at p

theorem EndBalance.shift (h : EndBalance es a b) (e : es.Perm ((u,z)::ts))
    (he : u = a ∨ a = b) : EndBalance ts z (if u = a then b else u) := by
  intro φ
  have eq : lineSum (fun i d => φ d - φ i) ((u,z)::ts) = φ b - φ a :=
    (Ten.perm_sum (e.map _)).symm.trans (h φ)
  rw [line_cons] at eq
  split <;> grind only

def ClosedIn (R : V → V → Prop) (xs : List (List (Edge V))) :=
  ∀ es ∈ xs, ∃ a, Travel R a a es

theorem EndBalance.trails (h : EndBalance es a b) {R : V → V → Prop}
    (sub : ∀ i z, (i,z) ∈ es → R i z) :
    ∃ path closed, Travel R a b path ∧ ClosedIn R closed ∧
      es.Perm (path ++ closed.flatten) := by
  have aux (n : Nat) (xs : List (Edge V)) (len : xs.length ≤ n)
      (i d : V) (bal : EndBalance xs i d) (inside : ∀ u v, (u,v) ∈ xs → R u v) :
      ∃ path closed, Travel R i d path ∧ ClosedIn R closed ∧
        xs.Perm (path ++ closed.flatten) := by
    induction n generalizing xs i d with
    | zero =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      by_cases eq : i = d
      · subst d
        exact ⟨[],[],.here _,by simp [ClosedIn],.refl _⟩
      obtain ⟨_,_,p⟩ := bal.depart eq
      have l := p.length_eq
      simp at l
    | succ n ih =>
      by_cases eq : i = d
      · subst d
        cases xs with
        | nil => exact ⟨[],[],.here _,by simp [ClosedIn],.refl _⟩
        | cons x ts =>
          obtain ⟨u,z⟩ := x
          have fld : EndBalance ts z u := by
            have g := bal.shift (.refl _) (.inr rfl)
            split at g <;> grind only
          obtain ⟨p,c,t,k,w⟩ := ih ts (by simpa using len) z u fld
            (fun _ _ h => inside _ _ (List.mem_cons_of_mem _ h))
          refine ⟨[],((u,z)::p)::c,.here _,?_,?_⟩
          · intro ed m
            rcases List.mem_cons.mp m with rfl|q
            · exact ⟨u,.next (inside _ _ List.mem_cons_self) t⟩
            exact k _ q
          exact .cons _ w
      obtain ⟨u,rest,order⟩ := bal.depart eq
      have short := order.length_eq
      simp only [List.length_cons] at short
      have rem : EndBalance rest u d := by simpa using bal.shift order (.inl rfl)
      obtain ⟨p,c,t,k,w⟩ := ih rest (by omega) u d rem
        (fun _ _ h => inside _ _ (order.mem_iff.mpr (List.mem_cons_of_mem _ h)))
      exact ⟨(i,u)::p,c,.next (inside _ _ (order.mem_iff.mpr List.mem_cons_self)) t,k,
        order.trans (.cons _ w)⟩
  exact aux _ es (Nat.le_refl _) a b h sub

end Xinghan.Joint
