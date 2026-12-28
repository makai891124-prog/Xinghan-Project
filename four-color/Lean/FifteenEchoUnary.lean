import FifteenEchoProtocol

/-!
同一张网采用未转动的核心时，全部两点读数仍等价于星汉第七实验的单坐标问题。符号翻转不改变错报的代价。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

open Edge
variable {n : Nat}
def quiet (q : Query n) (w : Word n) := measure false w q.1 q.2

def unary_set (R : Query n → Word n → Bool) :=
  (∀ q, reducible false (R q)) ∧
  (∃ q, ∀ w, R q w=false) ∧ (∀ i : Fin n, ∃ q, ∀ w, R q w=w i)

theorem true_old (n : Nat) : unary_set (n:=n) sees := by
  refine ⟨?_,⟨(central 4,central 4),fun _ => rfl⟩,fun i => ⟨probe i,reads i⟩⟩
  rintro ⟨a,b⟩
  cases a with
  | central k =>
    cases b with
    | central l => exact constant_read _ (j (core k) (core l))
    | next i h => exact unary _ i (fun u => j (core k) (constant (output u h)))
  | next i h =>
    cases b with
    | central k => exact unary _ i (fun u => j (constant (output u h)) (core k))
    | next a l =>
      have y : sees (next i h,next a l)=(fun _ : Word n => false) :=
        funext (fun w => internal w _ _ _ _)
      rw [y];exact constant_read _ _

theorem true_quiet (n : Nat) : unary_set (n:=n) quiet := by
  exact ⟨fun q => reduction_all false q.1 q.2,⟨(central 4,central 4),fun _ => by change chart false 4 4=false;decide⟩,
    fun i => ⟨(central 19,tap i),fun w => (one_read w i).1⟩⟩

theorem emulates {R S : Query n → Word n → Bool} (hr : unary_set R) (hs : unary_set S)
    (q : Query n) : ∃ (p : Query n) (b : Bool), ∀ w, R q w = (S p w ^^ b) := by
  obtain ⟨⟨i,k⟩,b,f,g⟩ := hr.1 q
  have z : i=0 := f rfl
  subst i
  simp only [ground] at g
  by_cases m : 0<k ∧ k≤n
  · obtain ⟨p,d⟩ := hs.2.2 ⟨k-1,by omega⟩
    exact ⟨p,b,fun w => by rw [g,d];simp [wire,m]⟩
  obtain ⟨p,d⟩ := hs.2.1
  exact ⟨p,b,fun w => by rw [g,d];simp [wire,m]⟩

def extra (c : Spent n) (q : Query n) (b : Bool) : Spent n :=
  fun w => c w + if quiet q w=b then 0 else 1

inductive QuietPlan (e : Nat) : Nat → Spent n → Prop where
  | done {t c} (h : ∀ x y, c x≤e → c y≤e → x=y) : QuietPlan e t c
  | query {t c} (q : Query n) (h : ∀ u, QuietPlan e t (extra c q u)) : QuietPlan e (t+1) c

theorem allowed_all (w : Word n) : Allowed (List.finRange n) (zero n) w := by
  intro i h
  exact (h (List.mem_finRange _)).elim

theorem quiet_transfer {c : Spent n} {e t : Nat} :
    QuietPlan e t c ↔ Learn e (Allowed (List.finRange n) (zero n)) c t := by
  constructor
  · intro f
    induction f with
    | done h => exact Learn.done (fun x y _ _ => h x y)
    | @query t c q _ ih =>
      obtain ⟨p,b,h⟩ := emulates (true_quiet n) (true_old n) q
      apply Learn.ask p
      intro u
      have a : after c p u=extra c q (u ^^ b) := by
        funext w
        simp [after,bill,extra,h]
      rw [a];exact ih _
  intro f
  induction f with
  | done h => exact QuietPlan.done (fun x y => h x y (allowed_all x) (allowed_all y))
  | @ask c t q _ ih =>
    obtain ⟨p,b,h⟩ := emulates (true_old n) (true_quiet n) q
    apply QuietPlan.query p
    intro u
    have a : extra c p u=after c q (u ^^ b) := by
      funext w
      simp [after,bill,extra,h]
    rw [a];exact ih _

theorem quiet_time (h : 0<n) (e t : Nat) :
    QuietPlan (n:=n) e t (fun _ => 0) ↔ n*(e+1)+e≤t := by
  rw [quiet_transfer]
  exact all_bits h _ e t

def score (R : Query n → Word n → Bool) (s : List (Query n)) (w v : Word n) :=
   (s.map (fun q => (R q w ^^ R q v).toNat)).sum

theorem same_score {R S : Query n → Word n → Bool} (hr : unary_set R) (hs : unary_set S)
    (s : List (Query n)) :
    ∃ r : List (Query n), r.length=s.length ∧ ∀ x y, score R s x y = score S r x y := by
  induction s with
  | nil => exact ⟨[],rfl,fun _ _ => rfl⟩
  | cons q s ih =>
    obtain ⟨r,l,g⟩ := ih
    obtain ⟨p,b,h⟩ := emulates hr hs q
    refine ⟨p::r,by simp [l],fun x y => ?_⟩
    have e (a b₀ c : Bool) : ((a ^^ c) ^^ (b₀ ^^ c)) = (a ^^ b₀) := by
      cases a <;> cases b₀ <;> cases c <;> rfl
    unfold score at *
    simp only [List.map_cons,List.sum_cons,g,h,e]

theorem old_score (s : List (Query n)) (x y : Word n) : score sees s x y=dif x y s := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    unfold score at *
    simp only [List.map_cons,List.sum_cons,ih,dif,bill]
    cases sees q x <;> cases sees q y <;> rfl

theorem old_bound (s : List (Query n)) (e : Nat) :
    Decodes (List.finRange n) (zero n) e s ↔
      ∀ x y, x≠y → 2*e+1≤score sees s x y := by
  simp only [old_score]
  constructor
  · intro ok x y d
    apply Nat.le_of_not_gt
    intro k
    obtain ⟨r,f,a,b⟩ := clash (x:=x) (y:=y) (s:=s) (i:=e) (j:=e) (by omega)
    exact d (ok x y r (allowed_all _) (allowed_all _) f a b)
  intro h x y r _ _ k a b
  apply Classical.byContradiction
  intro d
  have t := h _ _ d
  have p := gap (x:=x) (y:=y) k
  omega

theorem quiet_fixed (n e t : Nat) :
    (∃ s : List (Query n), (∀ x y, x≠y → 2*e+1≤score quiet s x y) ∧ s.length≤t)
      ↔ n*(2*e+1)≤t := by
  have k := fixed_time (List.nodup_finRange n) (zero n) e t
  rw [List.length_finRange] at k
  rw [← k]
  simp only [old_bound]
  constructor
  · rintro ⟨s,f,l⟩
    obtain ⟨r,b,a⟩ := same_score (true_quiet n) (true_old n) s
    exact ⟨r,fun x y p => by rw [← a];exact f _ _ p,by omega⟩
  rintro ⟨s,f,l⟩
  obtain ⟨r,b,a⟩ := same_score (true_old n) (true_quiet n) s
  exact ⟨r,fun x y p => by rw [← a];exact f _ _ p,by omega⟩

end Xinghan.Marked.Contact.Span.Echo
