import FifteenEchoDistance

/-!
给每个位置（含参照位）构造一个只翻此处的竞争者。每问最多累计两笔区别。只要还有未知位，所有位置都要获得至少 2e+1 笔。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {n : Nat}

/-- Flipping the grounded endpoint is equivalent to flipping every actual letter. -/
def spike (n k : Nat) : Word n := fun i => decide (k=0) ^^ decide (k=i.val+1)
def address (n i : Nat) := if i≤n then i else 0

theorem spike_alive (nonempty : 0<n) {k} (m : k≤n) : spike n k≠zero n := by
  intro h
  by_cases a : k=0
  · have b := congrFun h ⟨0,nonempty⟩
    simp [a,spike,zero] at b
  have b := congrFun h ⟨k-1,by omega⟩
  simp [a,spike,zero,show k-1+1=k by omega] at b

theorem spike_wire (n k i : Nat) : wire (spike n k) i =
    (decide (k=0) ^^ decide (k=address n i)) := by
  unfold wire address
  split
  next h =>
    rw [ite_eq_left h.2]
    simp [spike,show i-1+1=i by omega]
  next h =>
    split
    · simp [show i=0 by omega]
    simp

theorem spike_bill (n k : Nat) (q : Link) :
    (ask (spike n k) q).toNat ≤
     (if k=address n q.1 then 1 else 0)+(if k=address n q.2 then 1 else 0) := by
  have h : (ask (spike n k) q).toNat≤1 := by cases ask (spike n k) q <;> decide
  split
  · omega
  next f =>
    split
    · omega
    next g =>
      simp only [ask,spike_wire,decide_eq_false f,decide_eq_false g]
      simp

def subtotal (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => subtotal f m + f m

theorem plus (f g : Nat → Nat) (m : Nat) :
    subtotal (fun i => f i+g i) m=subtotal f m+subtotal g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [subtotal,ih];omega

theorem mean {m : Nat} {f g : Nat → Nat} (h : ∀ i, i<m → f i≤g i) :
    subtotal f m ≤ subtotal g m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    exact Nat.add_le_add (ih (fun i a => h _ (by omega))) (h m (by omega))

theorem single (j m : Nat) :
    subtotal (fun i => if i=j then 1 else 0) m = if j<m then 1 else 0 := by
  induction m with
  | zero => simp [subtotal]
  | succ m ih =>
    rw [subtotal,ih]
    split <;> split <;> split <;> omega

theorem flat_charge (r m : Nat) : subtotal (fun _ => r) m=m*r := by
  induction m with
  | zero => simp [subtotal]
  | succ m ih => rw [subtotal,ih,Nat.succ_mul]

theorem edge_charge (n : Nat) (q : Link) :
    subtotal (fun i => (ask (spike n i) q).toNat) (n+1) ≤ 2 := by
  have u := mean (m:=n+1) (fun i _ => spike_bill n i q)
  rw [plus,single,single] at u
  split at u <;> split at u <;> omega

theorem all_charge (n : Nat) (s : List Link) :
    subtotal (fun i => hits (spike n i) s) (n+1) ≤ s.length*2 := by
  induction s with
  | nil =>
    simp only [hits,flat_charge,Nat.mul_zero]
    exact Nat.zero_le _
  | cons q s ih =>
    have h := edge_charge n q
    simp only [hits,plus,List.length_cons];omega

theorem fixed_lower {e : Nat} {s : List Link}
    (alive : 0<n) (h : unique_read n e s) :
    (n+1)*(2*e+1) ≤ s.length*2 := by
  have g := (distance_iff e s).mp h
  rw [← flat_charge]
  exact Nat.le_trans (mean (fun i m => g _ (spike_alive alive (by omega)))) (all_charge n s)

end Xinghan.Marked.Contact.Span.Echo
