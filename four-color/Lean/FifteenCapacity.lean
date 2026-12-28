import FifteenAction

/-!
什么信息必须留下，取决于要复原哪一种观测。
只要位置时三个布尔位够用。还要相对符号时是六位。完整带号作用要七位。
固定宽度下的下界通过显式生成和可区分性得出，不按长度枚举历史。
-/

namespace Xinghan.Marked

def select7 (b : Bool) (w : List Trio) := if b then w else []

def wordX (i : Trio) :=
  select7 i.lo [e3,e5,e7] ++ select7 i.mid [e1,e6,e5] ++ select7 i.hi [e1,e7,e2]

def wordZ (i : Trio) :=
  select7 i.lo [e2,e4,e6] ++ select7 i.mid [e1,e4,e5] ++ select7 i.hi [e1,e2,e3]

theorem makeX (i : Trio) : code7 (wordX i) = ⟨i,e0,false⟩ := by
  rcases i with ⟨_|_,_|_,_|_⟩ <;> rfl

theorem makeZ (i : Trio) : code7 (wordZ i) = ⟨e0,i,false⟩ := by
  rcases i with ⟨_|_,_|_,_|_⟩ <;> rfl

theorem makeSign (b : Bool) : code7 (select7 b [e1,e1]) = ⟨e0,e0,b⟩ := by cases b <;> rfl

def realize7 (p : Op7) := wordZ p.phase ++ wordX p.move ++ select7 p.neg [e1,e1]

theorem realize_exact (p : Op7) : code7 (realize7 p) = p := by
  rw [realize7,code_append,code_append,makeX,makeZ,makeSign]
  simp [after]

theorem complete_action (l r : List Trio) :
    (∀ x, run7 l x = run7 r x) ↔ code7 l = code7 r := by
  constructor
  · intro h
    apply act_faithful
    intro v
    have k := congrArg rephase (h (rephase v))
    rw [run_exact,run_exact,rephase_twice,rephase_twice,rephase_twice] at k
    exact k
  intro h x
  rw [run_exact,run_exact,h]

def place7 (w : List Trio) (i : Trio) := (run7 w (i,false)).1
def flag7 (w : List Trio) (i : Trio) := (run7 w (i,false)).2
def relative7 (w : List Trio) (i : Trio) :=
  (place7 w i,flag7 w i ^^ flag7 w e0)

theorem place_action (w : List Trio) (i : Trio) : place7 w i = ax (code7 w).move i := by
  rw [place7,run_exact]; rfl

theorem rel_action (w : List Trio) (i : Trio) :
    relative7 w i = (ax (code7 w).move i, gauge i ^^ dp (code7 w).phase i ^^
      gauge (ax (code7 w).move i) ^^ gauge (code7 w).move) := by
  rw [relative7,place_action,flag7,flag7,run_exact,run_exact]
  have k : gauge e0 = false := rfl
  simp only [act,rephase,Bool.false_xor,ax_zero,dp_zero,Bool.xor_false,k]
  generalize gauge i = a
  generalize (code7 w).neg = b
  generalize dp (code7 w).phase i = c
  generalize gauge (ax (code7 w).move i) = d
  generalize gauge (code7 w).move = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem place_exact (l r : List Trio) :
    (∀ i, place7 l i = place7 r i) ↔ (code7 l).move = (code7 r).move := by
  constructor
  · intro h
    simpa [place_action] using h e0
  intro h i
  rw [place_action,place_action,h]

theorem rel_exact (l r : List Trio) :
    (∀ i, relative7 l i = relative7 r i) ↔
      (code7 l).move = (code7 r).move ∧ (code7 l).phase = (code7 r).phase := by
  constructor
  · intro h
    have a := (place_exact l r).mp (fun i => by have t := congrArg Prod.fst (h i); exact t)
    refine ⟨a,dp_separates (fun i => ?_)⟩
    have u := h i
    rw [rel_action,rel_action,a] at u
    simpa using u
  rintro ⟨a,b⟩ i
  rw [rel_action,rel_action,a,b]

def num3 (x : Trio) : Nat := x.lo.toNat + 2*x.mid.toNat + 4*x.hi.toNat

def abc (n : Nat) : Trio := ⟨decide (n%2 = 1),decide (n/2%2 = 1),decide (n/4%2 = 1)⟩

theorem bit_decide (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem xyz_num (n : Nat) : num3 (abc n) = n%8 := by
  rw [num3,abc]
  simp only [bit_decide]
  split <;> split <;> split <;> omega

def pack7 (p : Op7) := num3 p.move + 8*num3 p.phase + 64*p.neg.toNat

def unpack7 (n : Nat) : Op7 := ⟨abc n,abc (n/8),decide (n/64%2 = 1)⟩

theorem unpack_num (n : Nat) (h : n < 128) : pack7 (unpack7 n) = n := by
  simp only [pack7,unpack7,xyz_num,bit_decide]
  split <;> omega

theorem bits_bound {n b : Nat} (f : Nat → Nat)
    (range : ∀ i < n, f i < 2^b)
    (inj : ∀ i < n, ∀ j < n, f i = f j → i = j) : n ≤ 2^b := by
  have h : ((List.range n).map f).Nodup := by
    have aux (s : List Nat) (a : s.Nodup) (k : ∀ i ∈ s, i < n) : (s.map f).Nodup := by
      induction s with
      | nil => simp
      | cons i s ih =>
        obtain ⟨m,r⟩ := List.nodup_cons.mp a
        have sub : ∀ j ∈ s, j < n := fun _ z => k _ (List.mem_cons_of_mem _ z)
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih r sub⟩
        intro t
        obtain ⟨j,hj,e⟩ := List.mem_map.mp t
        exact m ((inj j (sub _ hj) i (k _ List.mem_cons_self) e) ▸ hj)
    exact aux _ List.nodup_range (fun _ m => List.mem_range.mp m)
  have t : (List.range n).map f ⊆ List.range (2^b) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (range i (List.mem_range.mp hi))
  simpa using h.length_le_of_subset t

def history7 (n : Nat) := realize7 (unpack7 n)

theorem seven_needed (b : Nat) (encode : List Trio → Nat) (range : ∀ l, encode l < 2^b)
    (faith : ∀ l r, encode l = encode r → ∀ x, run7 l x = run7 r x) : 7 ≤ b := by
  have k : 128 ≤ 2^b := by
    apply bits_bound (fun i => encode (history7 i)) (fun _ _ => range _)
    intro i hi j hj eq
    have z := (complete_action _ _).mp (faith _ _ eq)
    rw [history7,history7,realize_exact,realize_exact] at z
    exact (unpack_num i hi).symm.trans ((congrArg pack7 z).trans (unpack_num j hj))
  by_cases h : b ≤ 6
  · have t : 2^b ≤ 64 := Nat.pow_le_pow_right (by decide) h
    omega
  omega

theorem six_needed (b : Nat) (encode : List Trio → Nat) (range : ∀ l, encode l < 2^b)
    (faith : ∀ l r, encode l = encode r → ∀ i, relative7 l i = relative7 r i) : 6 ≤ b := by
  have k : 64 ≤ 2^b := by
    apply bits_bound (fun i => encode (history7 i)) (fun _ _ => range _)
    intro i hi j hj eq
    have z := (rel_exact _ _).mp (faith _ _ eq)
    simp only [history7,realize_exact,unpack7] at z
    have a := congrArg num3 z.1
    have c := congrArg num3 z.2
    simp only [xyz_num] at a c
    omega
  by_cases h : b ≤ 5
  · have t : 2^b ≤ 32 := Nat.pow_le_pow_right (by decide) h
    omega
  omega

theorem three_needed (b : Nat) (encode : List Trio → Nat) (range : ∀ l, encode l < 2^b)
    (faith : ∀ l r, encode l = encode r → ∀ i, place7 l i = place7 r i) : 3 ≤ b := by
  have k : 8 ≤ 2^b := by
    apply bits_bound (fun i => encode (history7 i)) (fun _ _ => range _)
    intro i hi j hj eq
    have z := (place_exact _ _).mp (faith _ _ eq)
    simp only [history7,realize_exact,unpack7] at z
    have a := congrArg num3 z
    simp only [xyz_num] at a
    omega
  by_cases h : b ≤ 2
  · have t : 2^b ≤ 4 := Nat.pow_le_pow_right (by decide) h
    omega
  omega

end Xinghan.Marked
