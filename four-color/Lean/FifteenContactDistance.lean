import FifteenContactAdversary

/-!
预先排好的问题允许相同的问题出现多次。给定的读数列可唯一纠正 e 个错误，当且仅当任意不同答案列在至少 2e+1 个位置上不同。
-/
namespace Xinghan.Marked.Contact.Fault

def loss (x : Kind) : List Kind → List Bool → Nat
  | q::l,b₀::r => fee q b₀ 1 x + loss x l r
  | _,_ => 0

def Reads (e : Nat) (l : List Kind) :=
  ∀ x y r, r.length=l.length → loss x l r ≤ e → loss y l r ≤ e → x=y

theorem local_triangle (x y q : Kind) (w₀ : Bool) :
    fee q (ask x q) 1 y ≤ fee q w₀ 1 x + fee q w₀ 1 y := by
  cases w₀ <;> cases h : ask x q <;> cases m : ask y q <;>
    simp [fee,h,m]

theorem triangle (x y : Kind) (l : List Kind) (r : List Bool) (hr : r.length=l.length) :
    dist x y l ≤ loss x l r + loss y l r := by
  induction l generalizing r with
  | nil => simp [dist]
  | cons q l ih =>
    cases r with
    | nil => simp at hr
    | cons t r =>
      have bound := ih r (by simpa using hr)
      have m := local_triangle x y q t
      simp only [dist,loss]
      omega

theorem midway (x y : Kind) (l : List Kind) (i j : Nat) (h : dist x y l ≤ i+j) :
    ∃ r : List Bool, r.length=l.length ∧ loss x l r ≤ i ∧ loss y l r ≤ j := by
  induction l generalizing i j with
  | nil => exact ⟨[],rfl,Nat.zero_le i,Nat.zero_le j⟩
  | cons q l ih =>
    simp only [dist] at h
    by_cases eq : ask x q = ask y q
    · obtain ⟨r,m,n,o'⟩ := ih i j (by omega)
      refine ⟨ask x q :: r,by simp [m],?_,?_⟩
      · simpa [loss,fee] using n
      simpa [loss,fee,eq] using o'
    have f : fee q (ask x q) 1 y = 1 := by simp [fee,Ne.symm eq]
    by_cases enough : 0 < j
    · obtain ⟨r,m,n,o'⟩ := ih i (j-1) (by omega)
      refine ⟨ask x q :: r,by simp [m],?_,?_⟩
      · simpa [loss,fee] using n
      rw [loss,f]
      omega
    obtain ⟨r,m,n,o'⟩ := ih (i-1) j (by omega)
    refine ⟨ask y q :: r,by simp [m],?_,?_⟩
    · simp [loss,fee,eq]
      omega
    simpa [loss,fee] using o'

theorem apart (e : Nat) (l : List Kind) :
    Reads e l ↔ ∀ x y, x ≠ y → 2*e+1 ≤ dist x y l := by
  constructor
  · intro h x y ne
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨r,m,n,s⟩ := midway x y l e e (by omega)
    exact ne (h x y r m n s)
  intro h x y r m n s
  by_cases eq : x=y
  · exact eq
  have := triangle x y l r m
  have := h x y eq
  omega

theorem positive (x y : Kind) (l : List Kind) (ne : x≠y) (same : Identifies l) :
    1 ≤ dist x y l := by
  suffices aux : ∀ s, dist x y s = 0 → ∀ q ∈ s, ask x q = ask y q by
    apply Nat.le_of_not_gt
    intro bad
    exact ne (same x y (aux l (by omega)))
  intro s
  induction s with
  | nil => simp
  | cons q s ih =>
    intro z t m
    simp only [dist] at z
    rcases List.mem_cons.mp m with rfl|hit
    · by_cases k : ask x t = ask y t
      · exact k
      have : fee t (ask x t) 1 y = 1 := by simp [fee,Ne.symm k]
      omega
    exact ih (by omega) t hit

theorem dist_append (x y : Kind) (l r : List Kind) :
    dist x y (l++r) = dist x y l + dist x y r := by
  induction l with
  | nil => simp [dist]
  | cons q l ih => simp [dist,ih,Nat.add_assoc]

end Xinghan.Marked.Contact.Fault
