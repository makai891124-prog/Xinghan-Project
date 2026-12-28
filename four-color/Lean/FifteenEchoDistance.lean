import FifteenEchoVolume

/-!
预先排好的异或问题。两个世界给出不同答案的次数恰好是它们的差在这些问题上回答真的次数。最少距离严格大于错报上限的两倍等价于无歧义恢复。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {n : Nat}
def zero (n : Nat) : Word n := fun _ => false
def diff (w v : Word n) : Word n := fun i => w i ^^ v i

theorem mix (w v : Word n) (i : Nat) :
    wire (diff w v) i=(wire w i ^^ wire v i) := by
  unfold wire diff
  split <;> rfl

theorem two_links (w v : Word n) (q : Link) :
    ask (diff w v) q=(ask w q ^^ ask v q) := by
  simp only [ask,mix]
  generalize wire w q.1=a
  generalize wire w q.2=b
  generalize wire v q.1=c
  generalize wire v q.2=d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem diff_zero (w v : Word n) : diff w v=zero n ↔ w=v := by
  constructor
  · intro h
    funext i
    have e := congrFun h i
    simpa [diff,zero] using e
  rintro rfl
  funext i; simp [diff,zero]

def hits (w : Word n) : List Link → Nat
  | [] => 0
  | q::s => (ask w q).toNat + hits w s

theorem hits_append (w : Word n) (u v : List Link) :
    hits w (u++v)=hits w u+hits w v := by
  induction u with
  | nil => simp [hits]
  | cons q s ih => simp [hits,ih,Nat.add_assoc]

def wrong (w : Word n) : List Link → List Bool → Nat
  | q::s,b::l => (b ^^ ask w q).toNat + wrong w s l
  | _,_ => 0

def unique_read (n e : Nat) (s : List Link) :=
  ∀ (x y : Word n) r, List.length r=s.length → wrong x s r ≤ e → wrong y s r ≤ e → x=y

def separation (n e : Nat) (s : List Link) :=
  ∀ w : Word n, w≠zero n → 2*e+1 ≤ hits w s

theorem distance {x y : Word n} {s r} (l : List.length r=List.length s) :
    hits (diff x y) s ≤ wrong x s r + wrong y s r := by
  induction s generalizing r with
  | nil => simp [hits]
  | cons q s ih =>
    cases r with
    | nil => simp at l
    | cons b r =>
      have h := ih (r:=r) (by simpa using l)
      have p : (ask (diff x y) q).toNat ≤
          (b ^^ ask x q).toNat + (b ^^ ask y q).toNat := by
        rw [two_links]
        cases b <;> cases ask x q <;> cases ask y q <;> decide
      simp only [hits,wrong]
      omega

theorem duplicate {x y : Word n} {s : List Link} {i k}
    (h : hits (diff x y) s ≤ i+k) :
    ∃ r, List.length r=s.length ∧ wrong x s r ≤ i ∧ wrong y s r ≤ k := by
  induction s generalizing i k with
  | nil => exact ⟨[],rfl,Nat.zero_le _,Nat.zero_le _⟩
  | cons q s ih =>
    rw [hits,two_links] at h
    by_cases f : ask x q=ask y q
    · obtain ⟨r,l,a,b⟩ := ih (i:=i) (k:=k) (by omega)
      exact ⟨ask x q::r,by simp [l],by simpa [wrong],by simpa [wrong,f]⟩
    have j : (ask x q ^^ ask y q).toNat=1 ∧ (ask y q ^^ ask x q).toNat=1 := by
      generalize ask x q=u at *
      generalize ask y q=v at *
      cases u <;> cases v <;> first | decide | contradiction
    by_cases g : 0<k
    · obtain ⟨r,l,a,b⟩ := ih (i:=i) (k:=k-1) (by omega)
      exact ⟨ask x q::r,by simp [l],by simpa [wrong],by rw [wrong,j.1];omega⟩
    obtain ⟨r,l,a,b⟩ := ih (i:=i-1) (k:=k) (by omega)
    exact ⟨ask y q::r,by simp [l],by rw [wrong,j.2];omega,by simpa [wrong]⟩

theorem distance_iff (e : Nat) (s : List Link) :
    unique_read n e s ↔ separation n e s := by
  constructor
  · intro h w u
    have z : diff w (zero n)=w := by funext i; simp [diff,zero]
    apply Nat.le_of_not_gt
    intro k
    obtain ⟨r,l,a,b⟩ := duplicate (x:=w) (y:=zero n) (s:=s) (i:=e) (k:=e) (by rw [z];omega)
    exact u (h _ _ _ l a b)
  intro h x y r l a b
  apply (diff_zero _ _).mp
  apply Classical.byContradiction
  intro d
  have j := h _ d
  have p := distance (x:=x) (y:=y) l
  omega

end Xinghan.Marked.Contact.Span.Echo
