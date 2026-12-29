import FifteenMirrorSeparate

/-!
只剩一个允许起点时，代表边上放任何点数都有非零相位。还剩两个时，放一或二点恰好不抵消。事先每环一点同时保住所有可行虚线参数。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}
variable {s L : List E} {ρ : Row E} {b c d : E → P}

def Free (r : Mark) := ∃ y, r=.two y false
def Relays (D : List (E × Mark)) (d : E → P) :=
  ∀ p∈D, Free p.2 → d p.1≠.z

theorem on_two (x k : P) :
    factor (.two x false) k = if k=.z then 0 else exp (k*x) := by
  cases x <;> cases k <;> rfl

theorem on_one (x y k : P) :
    factor (.one x y) k = if x=y then exp (k*x) else 0 := by
  cases x <;> cases y <;> cases k <;> rfl

theorem effect {r : Mark} (h : r≠.unit) (k : P) :
    factor r k≠0 ↔ (∃ i, act r i=some i) ∧ (Free r → k≠.z) := by
  cases r with
  | unit => contradiction
  | void =>
    have e : factor .void k=0 := by cases k <;> rfl
    simp [e,act]
  | two y p =>
    cases p with
    | true =>
      have e : factor (.two y true) k=0 := by cases y <;> cases k <;> rfl
      have g (i : P) : act (.two y true) i≠some i := by cases i <;> cases y <;> decide
      simp [e,g]
    | false =>
      have a : ∃ i, act (.two y false) i=some i := ⟨y+.a,by cases y <;> rfl⟩
      rw [and_iff_right a,on_two]
      by_cases e : k=.z <;> simp [Free,e,exp_nz]
  | one x y =>
    have a : (∃ i, act (.one x y) i=some i) ↔ x=y := by
      constructor
      · rintro ⟨i,h⟩
        simp only [act] at h
        split at h
        · exact (show i=x by assumption).symm.trans (Option.some.inj h).symm
        cases h
      rintro rfl
      exact ⟨x,by simp [act]⟩
    rw [a,on_one]
    by_cases t : x=y <;> simp [t,Free,exp_nz]

theorem nonempty (i : P) (s : List P) : record (i::s)≠.unit := by
  intro h
  have t := congrFun (record_eq (i::s)) i
  simp [h,act,run,turn] at t

theorem active (B : List (List (E × E))) (f : E → P) :
    ∀ p ∈ tickets f B, p.2≠.unit := by
  induction B with
  | nil => simp [tickets]
  | cons A B ih =>
    cases A with
    | nil => exact ih
    | cons v A =>
      obtain ⟨x,y⟩ := v
      intro p h
      rw [tickets,List.mem_cons] at h
      rcases h with rfl|h
      · exact nonempty (f y) (letters f A)
      exact ih _ h

theorem product (u : ∀ p∈D, p.2≠.unit) (d : E → P) :
    amount d D≠0 ↔ Possible D (fun _ _ => True) ∧ Relays D d := by
  induction D with
  | nil => simp [amount,one_nz,Possible,Relays]
  | cons p D ih =>
    obtain ⟨x,r⟩ := p
    rw [amount,Ribbon.nz_product,effect (u _ List.mem_cons_self),
      ih (fun p t => u p (List.mem_cons_of_mem _ t))]
    simp only [Possible,Relays,List.forall_mem_cons,true_and]
    grind only

variable [DecidableEq E]

theorem per_ring (l : Layout B) (f d : E → P) :
    read (names (web B)) (inspect (wires B) f (test (web B))) (paint d (chairs B))≠0 ↔
    Safe f B ∧ Relays (tickets f B) d := by
  rw [exact_factor l,product (active B f),free]

theorem no_loss (l : Layout B) (f : E → P)
    (u : ∀ x∈chairs B, d x≠.z) :
    read (names (web B)) (inspect (wires B) f (test (web B))) (paint d (chairs B))≠0 ↔
    Safe f B := by
  rw [per_ring l]
  refine and_iff_left ?_
  intro p h _
  apply u
  rw [←chairs_eq B f]
  exact List.mem_map.mpr ⟨p,h,rfl⟩

end Xinghan.Marked.Mirror
