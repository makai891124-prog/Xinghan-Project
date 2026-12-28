import FifteenFrameCapacity

/-!
逐字两问达到极限时，方向辨认仍需两问。随答提问时有八个方向和任意长度的独立词，至少需要词长加三问。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

theorem equal_charge {u v : Nat → Nat} {k} (p : ∀ i, i<k → u i ≤ v i)
    (e : subtotal u k=subtotal v k) : ∀ i, i<k → u i=v i := by
  induction k with
  | zero => exact fun i t => (Nat.not_lt_zero i t).elim
  | succ k ih =>
    have z : ∀ i, i<k → u i ≤ v i := fun i t => p i (by omega)
    have a := mean z
    have b := p k (by omega)
    rw [subtotal,subtotal] at e
    intro i t
    by_cases j : i=k
    · rw [j];omega
    exact ih z (by omega) i (by omega)

theorem balanced {s : List (Shadow n)} (h : Paid 1 s) (b : charge s=2*n) :
    ∀ i : Fin n, (bin i.val s).length=2 := by
  have m : ∀ j, j<n → 2≤(bin j s).length := two_directions (e:=0) h
  have t : subtotal (fun _ => 2) n=charge s := by rw [flat_charge,b,Nat.mul_comm]
  exact fun i => (equal_charge m t i.val i.isLt).symm

theorem extreme {s : List (Shadow n)} (h : Paid 1 s) (b : charge s=2*n) :
    2≤(constants s).length := by
  apply Nat.le_of_not_gt
  intro k
  obtain ⟨a,t,e,q⟩ := one_question (constants s) (by omega)
  obtain ⟨w,v,g⟩ := shared_letter s h a t (balanced h b)
  have bad := h.known _ _ w v (.inl e)
  rw [clash s a t w v g q] at bad
  omega

theorem clean_need {s : List (Query n)} (g : Narrow 1 s) : 3*n+2≤s.length := by
  obtain ⟨r,h⟩ := shadows s
  have p := pays g h
  have a := point_need (e:=0) p
  have b := remote_floor p
  have c := mirror_need p
  rw [h.1,invoice]
  by_cases t : charge r=2*n
  · have d := extreme p t
    omega
  omega

def strategy (n t : Nat) := Learn (@read n) (fun _ => True) t

def pack3 (a b c : Bool) : Face :=
  ⟨a.toNat+2*b.toNat+4*c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩
def add3 (w : Word (n+3)) : State n := (pack3 (w 0) (w 1) (w 2),fun i => w ⟨i.val+3,by omega⟩)

theorem three_inj : Function.Injective (@add3 n) := by
  have k : ∀ a b c r s t, pack3 a b c=pack3 r s t → a=r ∧ b=s ∧ c=t := by decide
  intro x y h
  have z := k (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (congrArg Prod.fst h)
  funext i
  by_cases g : i.val<3
  · have u : i=0 ∨ i=1 ∨ i=2 := by
      have h₀ : (0 : Fin (n+3)).val=0 := rfl
      have h₁ : (1 : Fin (n+3)).val=1 := rfl
      have h₂ : (2 : Fin (n+3)).val=2 := rfl
      omega
    rcases u with rfl|rfl|rfl
    · exact z.1
    · exact z.2.1
    exact z.2.2
  let j : Fin n := ⟨i.val-3,by omega⟩
  have w : (⟨j.val+3,by omega⟩ : Fin (n+3))=i := by apply Fin.ext;dsimp [j];omega
  rw [←w]
  exact congrFun (congrArg Prod.snd h) j

theorem adaptive_need {t} (h : strategy n t) : n+3≤t := trees h add3 three_inj

end Xinghan.Marked.Contact.Span.Echo.Compass
