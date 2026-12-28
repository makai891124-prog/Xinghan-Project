import FifteenPathOrder

/-!
逐一问各组的相邻差。错报额度只有一个，无需假设按固定组序提问。接收完时，所有候选至多在一个实际位置上不同。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {o : Order s} {c : Spent n} {z : Reads} {i j k t : Nat}

def seen (o : Order s) (l : List Index) (z : Reads) (c : Spent n) :=
  ∀ w, c w ≤ 1 →
    (∀ y ∈ l, ask w (compare o y) = z y) ∨
    (c w=1 ∧ ∃ x ∈ l, ∀ y ∈ l,
      (ask w (compare o y) ^^ z y)=decide (y=x))

def put (z : Reads) (x : Index) (b : Bool) : Reads :=
  fun y => if y=x then b else z y

theorem record {l : List Index} (h : seen o l z c) (x : Index) (b : Bool) :
    seen o (x::l) (put z x b) (step c (compare o x) b) := by
  intro w m
  by_cases a : ask w (compare o x)=b
  · have p : step c (compare o x) b w=c w := by simp [step,a]
    rw [p] at m ⊢
    rcases h w m with g|⟨e,u,r,bad⟩
    · left
      intro y u
      by_cases t : y=x
      · subst y;simp [a,put]
      have d : y∈l := by simpa [t] using u
      simp [put,t,g y d]
    by_cases d : x=u
    · left
      intro y l'
      by_cases t : y=x
      · subst y;simp [a,put]
      have r' : y∈l := by simpa [t] using l'
      simpa [←d,t,put] using bad y r'
    right
    refine ⟨e,u,List.mem_cons_of_mem _ r,fun y l' => ?_⟩
    by_cases t : y=x
    · subst y;simp [put,a,d]
    have r' : y∈l := by simpa [t] using l'
    simp [put,t,bad y r']
  have u : c w=0 ∧ step c (compare o x) b w=1 := by
    simp [step,a] at m ⊢
    exact m
  rcases h w (by omega) with g|⟨e,_⟩
  · right
    refine ⟨u.2,x,by simp,fun y l' => ?_⟩
    by_cases t : y=x
    · subst y
      simp [put,a]
    have r' : y∈l := by simpa [t] using l'
    simp [put,t,g y r']
  omega

theorem lay {l todo : List Index}
    (known : seen o l z c) (rights : ∀ x ∈ todo, Legal s x)
    (finish : ∀ z c, seen o (todo.reverse++l) z c → Walk o t c) :
    Walk o (todo.length+t) c := by
  induction todo generalizing l z c with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact finish z c (by simpa using known)
  | cons x tail ih =>
    rw [List.length_cons,Nat.succ_add]
    apply Walk.askOne (Or.inl ⟨x,rights x (by simp),rfl⟩)
    intro b
    exact ih (record known x b) (fun y r => rights y (by simp [r]))
      (fun z c p => finish z c (by simpa using p))

end Xinghan.Marked.Contact.Span.Echo.Local
