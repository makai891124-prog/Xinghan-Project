import FifteenContactCalc

/-!
把可放点的位置限制为真实边。第 0,1 两列固定为 1 和 ω，
其余列依次读取独立变量。程序还要验证这些位置确实出现在输入边表上。
-/
namespace Xinghan.Marked.Contact
open Q
variable {n : Nat}

def atPos : {n : Nat} → Nat → Points n → Q
  | _, _, .nil => 0
  | _, 0, .cons x _ => x
  | _, i+1, .cons _ r => atPos i r

theorem position {i : Nat} (h : i < n) :
    ∃ e : Powers n, wt e = 1 ∧ atPos i = nmul e := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      refine ⟨.cons 1 (blanks n),by simp [wt,blanks_wt],?_⟩
      funext x
      cases x
      simp [atPos,nmul,raisedQ,blanks_at]
    | succ i =>
      obtain ⟨e,w,k⟩ := ih (show i < n by omega)
      refine ⟨.cons 0 e,by simp [wt,w],?_⟩
      funext x
      cases x
      simp [atPos,nmul,raisedQ,k]

theorem wt_axis (e : Powers n) (h : wt e = 1) : ∃ i < n, nmul e = atPos i := by
  induction e with
  | nil => rw [wt] at h;omega
  | @cons n j t ih =>
    rw [wt] at h
    by_cases z0 : j = 0
    · obtain ⟨i,u,v⟩ := ih (by omega)
      subst j
      refine ⟨i+1,by omega,?_⟩
      funext x
      cases x
      simp [atPos,nmul,raisedQ,v]
    have k : j = 1 := by omega
    have unit : ∀ y, nmul t y = 1 := by
      rcases split_powers t with ⟨_,eq⟩|⟨_,_,_,eq,_⟩
      · exact eq
      omega
    subst j
    refine ⟨0,by omega,?_⟩
    funext x
    cases x
    simp [atPos,nmul,raisedQ,unit]

def slot : Nat → Points n → Q
  | 0, _ => 1
  | 1, _ => exp .a
  | i+2, x => atPos i x

def read : List Nat → Points n → Q
  | [], _ => 0
  | i::t, x => slot i x + read t x

def available (labels : List (List Nat)) (f : Points n → Q) :=
  ∃ row ∈ labels, f = read row

def spans (n : Nat) (labels : List (List Nat)) : Bool :=
  decide ([0] ∈ labels ∧ [1] ∈ labels ∧ [0,1] ∈ labels) &&
  (List.range n).all (fun i => decide ([i+2] ∈ labels)) &&
  labels.all fun row => row.all fun i => decide (i < n+2)

theorem linear_slot {i : Nat} (h : i<n+2) : Pay n 1 (slot i) := by
  match i with
  | 0 => exact pay_fixed n 1
  | 1 => exact pay_fixed n (exp .a)
  | k+2 =>
    obtain ⟨e,w,g⟩ := position (show k<n by omega)
    change Pay n 1 (atPos k)
    rw [g]
    exact .full _ w

theorem linear_read {row : List Nat} (h : ∀ i ∈ row, i<n+2) : Pay n 1 (read row) := by
  induction row with
  | nil => exact pay_fixed n 0
  | cons i r ih =>
    exact Pay.add (linear_slot (h i List.mem_cons_self))
      (ih fun j u => h j (List.mem_cons_of_mem _ u))

theorem places {labels : List (List Nat)} (h : spans n labels = true) :
    StarDots (n:=n) (available labels) := by
  simp only [spans,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨⟨⟨r,s,t⟩,axis⟩,lim⟩ := h
  have full (q : P) : available labels (n:=n) (fun _ => exp q) := by
    cases q with
    | z => exact ⟨[0],r,rfl⟩
    | a => exact ⟨[1],s,rfl⟩
    | b => exact ⟨[0,1],t,rfl⟩
  refine ⟨⟨?_,full .z,full .a,?_⟩,full⟩
  · rintro f ⟨row,u,rfl⟩
    exact linear_read (lim row u)
  intro e w
  obtain ⟨i,lt,g⟩ := wt_axis e w
  refine ⟨[i+2],axis i lt,?_⟩
  rw [g]
  funext x
  simp [read,slot]

def allAt : (n : Nat) → (Points n → Bool) → Bool
  | 0, f => f .nil
  | d+1, f =>
    allAt d (fun x => f (.cons 0 x)) &&
    allAt d (fun x => f (.cons 1 x)) &&
    allAt d (fun x => f (.cons (exp .a) x)) &&
    allAt d (fun x => f (.cons (exp .b) x))

theorem all_ok (f : Points n → Bool) (test : allAt n f = true) : ∀ x, f x = true := by
  induction n with
  | zero =>
    intro x
    cases x
    exact test
  | succ m ih =>
    rw [allAt] at test
    simp only [Bool.and_eq_true] at test
    intro x
    cases x with
    | cons q r =>
      rcases q with _|(_|_|_)
      · exact ih _ test.1.1.1 r
      · exact ih _ test.1.1.2 r
      · exact ih _ test.1.2 r
      exact ih _ test.2 r

def mass : List (List Nat) → Points n → Q
  | [], _ => 1
  | l::ls, x => read l x * mass ls x

def tabulates (l : Cloud n) (rows : List (List Nat)) :=
  allAt n fun x => decide (cloudAt l x = mass rows x)

def receipts (n : Nat) (rows rim : List (List Nat)) : Signal :=
  fun k c => ∃ t : List (Points n → Q), (t.length : Int)+k = (3*((n:Int)+2)-rows.length) ∧
    (∀ f ∈ t, available rim f) ∧ (collectQ fun x => mass rows x * readDots t x) = c

theorem from_rows {rows rim : List (List Nat)} {l : Cloud n} {m : Nat} {c : Kind}
    (s : spans n rim = true)
    (eq : tabulates l rows = true)
    (v : valid (3*((n:Int)+2)-rows.length) l m = true)
    (out : lookup (3*((n:Int)+2)-rows.length) l m = c) :
    Law (receipts n rows rim) ∧ kind (receipts n rows rim) = c := by
  have rows_ok : mass rows = cloudAt l := by
    funext x
    exact (of_decide_eq_true (all_ok _ eq x)).symm
  have same : receipts n rows rim = data (3*((n:Int)+2)-rows.length) l (available rim) := by
    unfold receipts
    rw [rows_ok]
    rfl
  rw [same,← out]
  exact lookup_ok (places s) v

end Xinghan.Marked.Contact
