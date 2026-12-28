import FifteenContactQuestions

/-!
把读数按剩余点数 k 放入四层。对应的通常多项式次数是 3-k。
两端各一维，中间两层各两维。保留线性张成的子空间即可，
不要求一个形式和本身就是实际的某一次放点操作。
-/

namespace Xinghan.Marked.Contact
open Q

def slice (k : Int) (x : Q) := if k=0 then echo x else x

inductive Span (R : Signal) (k : Int) : Q → Prop where
  | zero : Span R k 0
  | dot {x : Q} (pos : 0 ≤ k) (cap : k ≤ 3) (g : R k x) : Span R k (slice k x)
  | add {x y : Q} (u : Span R k x) (v : Span R k y) : Span R k (x+y)

def space (R : Signal) : Signal := fun k => Span R k

variable {R S : Signal} {k : Int} {x y : Q} {p : P}

theorem place_in {q : P} (lo : 0 < k) (hi : k ≤ 3) (t : Can R k q) :
    Span R k (exp q) := by
  have w := Span.dot (R:=R) (k:=k) (x:=exp q) (by omega) hi t
  simpa [slice,show k ≠ 0 by omega] using w

theorem base_iff : Span R 0 1 ↔ Avoid R 0 .z := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    suffices ∀ u, Span R 0 u → u = 0 from one_nz (this 1 h)
    intro u v
    induction v with
    | zero => rfl
    | dot _ _ g =>
      simp only [slice,ite_true]
      rcases echo_bit _ with eq|eq
      · exact eq
      obtain ⟨q,f,t⟩ := (wire_trace _).mp eq
      subst_vars
      exact (n ⟨q,g,t⟩).elim
    | add _ _ i j => rw [i,j,add0]
  rintro ⟨q,u,v⟩
  have t := Span.dot (R:=R) (k:=0) (x:=exp q) (by decide) (by decide) u
  simpa [slice,(wire_trace (exp q)).mpr ⟨q,rfl,v⟩] using t

theorem by_ray (lo : 0 < k) (lock : ¬ Avoid R k p)
    (u : Span R k x) : Fixed p x := by
  induction u with
  | zero => exact .inl rfl
  | @dot x _ _ g =>
    rw [slice,ite_eq_right (show k ≠ 0 by omega)]
    cases x with
    | dark => exact Or.inl rfl
    | exp q =>
      have e : q=p := Classical.byContradiction fun ne => lock ⟨q,g,ne⟩
      exact Or.inr (congrArg exp e)
  | add _ _ r t => exact fixed_add r t

theorem away_iff (lo : 0 < k) (hi : k ≤ 3) :
    Avoid R k p ↔ ∃ q, Span R k (exp q) ∧ q ≠ p := by
  constructor
  · rintro ⟨q,u,v⟩
    exact ⟨q,place_in lo hi u,v⟩
  rintro ⟨q,u,v⟩
  apply Classical.byContradiction
  intro no
  rcases by_ray lo no u with z0|e
  · contradiction
  exact v (Q.exp.inj e)

theorem third {u v r : P} (i : u ≠ v) (j : u ≠ r) (m : v ≠ r) :
    exp v + exp r = exp u := by
  revert i j m
  cases u <;> cases v <;> cases r <;> decide

theorem outside (lo : 0 < k) (hi : k ≤ 3) (miss : ¬ Span R k (exp p)) :
    ∃ q, p ≠ q ∧ ¬ Avoid R k q := by
  by_cases live : ∃ u, Can R k u
  · obtain ⟨u,a₀⟩ := live
    have v := place_in lo hi a₀
    have ne : p ≠ u := fun eq => miss (eq ▸ v)
    refine ⟨u,ne,?_⟩
    rintro ⟨q,c,h⟩
    have w := place_in lo hi c
    have n : p ≠ q := fun eq => miss (eq ▸ w)
    apply miss
    rw [← third ne n (Ne.symm h)]
    exact .add v w
  exact ⟨_,Ne.symm (different p),fun ⟨q,u,_⟩ => live ⟨q,u⟩⟩

theorem view_incl (h : Law R) (e : view R = view S) (m : Span R k x) : Span S k x := by
  have low := congrArg View.base e
  have r := congrArg View.first e
  have w := congrArg View.second e
  have cap := congrArg View.high e
  simp only [view] at low r w cap
  induction m with
  | zero => exact .zero
  | add _ _ i j => exact .add i j
  | @dot x pos bound g =>
    by_cases non : k=0
    · subst k
      change Span S 0 (echo x)
      rcases echo_bit x with z0|one
      · rw [z0];exact .zero
      rw [one,base_iff,← low,← base_iff,← one]
      exact Span.dot (by decide) (by decide) g
    rw [slice,ite_eq_right non]
    cases x with
    | dark => exact .zero
    | exp p =>
      have y : Can R k p := g
      by_cases top : k=3
      · subst k
        have eq := floorTest h y
        subst p
        exact place_in (by decide) (by decide) (cap ▸ y)
      apply Classical.byContradiction
      intro notin
      obtain ⟨q,v,no⟩ := outside (by omega) bound notin
      have u : Avoid R k q := ⟨p,y,v⟩
      rcases show k=1 ∨ k=2 by omega with i|i
      · subst k; rw [r] at u; exact no u
      subst k; rw [w] at u; exact no u

theorem same_space (h : Law R) (g : Law S) :
    kind R = kind S ↔ space R = space S := by
  rw [same h g]
  constructor
  · intro eq
    exact funext fun k => funext fun x =>
      propext ⟨view_incl h eq,view_incl g eq.symm⟩
  intro eq
  have top : Can R 3 .z = Can S 3 .z := by
    rw [← high_detect h,← high_detect g]
    rw [away_iff (by decide) (by decide),away_iff (R:=S) (by decide) (by decide)]
    change (∃ q, space R 3 (exp q) ∧ _) = (∃ q, space S 3 (exp q) ∧ _)
    rw [eq]
  have test (j : Int) (u : 0<j) (v : j≤3) : Avoid R j = Avoid S j := by
    funext p
    rw [away_iff u v,away_iff (R:=S) u v]
    change (∃ q, space R j (exp q) ∧ _) = (∃ q, space S j (exp q) ∧ _)
    rw [eq]
  have bot : Avoid R 0 .z = Avoid S 0 .z := by
    rw [← base_iff,← base_iff]
    exact congrArg (fun t : Signal => t 0 1) eq
  rw [view,view,top,test 2 (by decide) (by decide),test 1 (by decide) (by decide),bot]

end Xinghan.Marked.Contact
