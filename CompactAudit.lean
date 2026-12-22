import Std
set_option autoImplicit false

/- Integer part of the audit. All variables are unbounded natural numbers.
   Rep G n c means an actual tree of value n and exact cost c.
   No assumption about the existence or computability of an optimum. -/
namespace CompactAudit
abbrev System := Nat → Nat → Prop
variable {G H : System} {n c x a y b : Nat}

def Good (G : System) : Prop :=
  ∀ m w, G m w → 6 ≤ m ∧ 0 < w ∧ 9*m^3 ≤ 8*3^w

inductive Rep (G : System) : Nat → Nat → Prop
| unit : Rep G 1 1
| atom {m w : Nat} : G m w → Rep G m w
| times {x a y b : Nat} : Rep G x a → Rep G y b → Rep G (x*y) (a+b)
| inc {x a : Nat} : Rep G x a → Rep G (x+1) (a+1)

-- Numerical form of the witness criterion (5) for c = 2.
def InK (G : System) (n k : Nat) : Prop :=
  ∃ l c, Rep G (n*3^l) c ∧ c ≤ 3*(k+l)+2

theorem monotone (sub : ∀ m w, G m w → H m w) (p : Rep G n c) : Rep H n c := by
  induction p with
  | unit => exact .unit
  | atom h => exact .atom (sub _ _ h)
  | times _ _ i j => exact .times i j
  | inc _ i => exact .inc i

theorem monotoneK {k : Nat} (sub : ∀ m w, G m w → H m w)
    (p : InK G n k) : InK H n k := by
  obtain ⟨l, c, t, bound⟩ := p
  exact ⟨l, c, monotone sub t, bound⟩

theorem succCube (h : 3 ≤ x) : (x+1)^3 ≤ 3*x^3 := by
  have t := Nat.pow_le_pow_left (show 3*(x+1) ≤ 4*x by omega) 3
  rw [Nat.mul_pow, Nat.mul_pow] at t
  omega

theorem lower (g : Good G) (t : Rep G n c) :
    0 < n ∧ 0 < c ∧ n^3 ≤ 3^c := by
  induction t with
  | unit => decide
  | @atom m w h =>
    obtain ⟨hn,hc,hs⟩ := g m w h
    exact ⟨by omega, hc, by omega⟩
  | times _ _ i j =>
    refine ⟨Nat.mul_pos i.1 j.1, Nat.add_pos_left i.2.1 _, ?_⟩
    rw [Nat.mul_pow, Nat.pow_add]
    exact Nat.mul_le_mul i.2.2 j.2.2
  | @inc x a _ i =>
    obtain ⟨h,hc,hs⟩ := i
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.pow_succ 3 a]
    by_cases he : x ≥ 3
    · have := succCube he
      omega
    by_cases hv : x = 1
    · subst x
      have := Nat.pow_le_pow_right (by decide : 0 < 3) hc
      omega
    have hx : x = 2 := by omega
    subst x
    have ha : a ≥ 2 := by
      by_cases hh : a = 1
      · subst a
        contradiction
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 3) ha
    omega

-- Log-free version of Lemma 6, before dividing by powers of three.
theorem compareTrees (g : Good G) (t : Rep G n c) :
    Rep H n c ∨ ∃ m w, G m w ∧ ¬ H m w ∧ 6 ≤ n ∧ n^3 * 3^w ≤ m^3 * 3^c := by
  induction t with
  | unit => exact .inl .unit
  | @atom m w h =>
    by_cases h' : H m w
    · exact .inl (.atom h')
    exact .inr ⟨m,w,h,h',(g _ _ h).1,Nat.le_refl _⟩
  | @times x a y b r s i j =>
    have ⟨hx,_,bx⟩ := lower g r
    have ⟨hy,_,by'⟩ := lower g s
    rcases i with i|⟨m,w,u,v,l,z⟩
    · rcases j with j|⟨m,w,u,v,l,z⟩
      · exact .inl (.times i j)
      right
      refine ⟨m,w,u,v, Nat.le_trans l (Nat.le_mul_of_pos_left _ hx), ?_⟩
      rw [Nat.mul_pow, Nat.pow_add]
      calc
        _ = x^3 * (y^3 * 3^w) := by ac_rfl
        _ ≤ 3^a * (m^3 * 3^b) := Nat.mul_le_mul bx z
        _ = _ := by ac_rfl
    right
    refine ⟨m,w,u,v, Nat.le_trans l (Nat.le_mul_of_pos_right _ hy), ?_⟩
    rw [Nat.mul_pow, Nat.pow_add]
    calc
      _ = (x^3 * 3^w) * y^3 := by ac_rfl
      _ ≤ (m^3 * 3^a) * 3^b := Nat.mul_le_mul z by'
      _ = _ := by ac_rfl
  | @inc x a _ i =>
    rcases i with h|⟨m,w,u,v,l,z⟩
    · exact .inl (.inc h)
    right
    refine ⟨m,w,u,v,by omega, ?_⟩
    rw [Nat.pow_succ 3 a]
    calc
      _ ≤ 3*x^3 * 3^w := Nat.mul_le_mul_right _ (succCube (by omega))
      _ = 3 * (x^3 * 3^w) := by ac_rfl
      _ ≤ 3 * (m^3 * 3^a) := Nat.mul_le_mul_left _ z
      _ = _ := by ac_rfl

theorem raise (n l : Nat) : (n*3^l)^3 = n^3 * 3^(3*l) := by
  rw [Nat.mul_pow, Nat.mul_comm 3 l, Nat.pow_mul]

theorem localization {k : Nat} (g : Good G) (p : InK G n k) (q : ¬ InK H n k) :
    ∃ m w, G m w ∧ ¬ H m w ∧ n^3 * 3^w ≤ m^3 * 3^(3*k+2) := by
  obtain ⟨l,c,t,bnd⟩ := p
  rcases compareTrees (H := H) g t with u|⟨m,w,h,h',_,z⟩
  · exact False.elim (q ⟨l,c,u,bnd⟩)
  refine ⟨m,w,h,h',?_⟩
  rw [raise] at z
  apply Nat.le_of_mul_le_mul_right (c := 3^(3*l)) _ (by exact Nat.pow_pos (by decide))
  calc
    _ = n^3 * 3^(3*l) * 3^w := by ac_rfl
    _ ≤ m^3 * 3^c := z
    _ ≤ m^3 * 3^(3*k+2+3*l) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [Nat.pow_add, Nat.mul_assoc]

-- Near means defect strictly below 4*eta.
def Near (n c : Nat) : Prop := 4096 * 3^c < 6561 * n^3

def Eligible (G : System) : Prop :=
  ∀ m w, G m w → Near m w → w % 3 = 2

inductive ProductForm (G : System) : Nat → Nat → Nat → Prop
| three : ProductForm G 3 3 0
| two : ProductForm G 2 2 1
| atom {m w : Nat} : G m w → w % 3 = 2 → ProductForm G m w 1
| times {x y a b h j : Nat} : ProductForm G x a h → ProductForm G y b j →
    ProductForm G (x*y) (a+b) (h+j)

theorem nearProduct (g : Good G) (e : Eligible G) (t : Rep G n c)
    (q : Near n c) : ∃ h, ProductForm G n c h := by
  induction t with
  | unit => exact False.elim ((by unfold Near; decide : ¬ Near 1 1) q)
  | atom h => exact ⟨1,.atom h (e _ _ h q)⟩
  | @times x a y b r s i j =>
    have left : Near x a := by
      unfold Near at *
      rw [Nat.pow_add, Nat.mul_pow] at q
      apply Nat.lt_of_not_ge
      intro h
      have z := Nat.mul_le_mul h (lower g s).2.2
      rw [Nat.mul_assoc, Nat.mul_assoc] at z
      exact Nat.not_le_of_lt q z
    have right : Near y b := by
      unfold Near at *
      rw [Nat.pow_add, Nat.mul_pow, Nat.mul_comm (3^a), Nat.mul_comm (x^3)] at q
      apply Nat.lt_of_not_ge
      intro h
      have z := Nat.mul_le_mul h (lower g r).2.2
      rw [Nat.mul_assoc, Nat.mul_assoc] at z
      exact Nat.not_le_of_lt q z
    obtain ⟨h,hh⟩ := i left
    obtain ⟨k,hk⟩ := j right
    exact ⟨h+k,.times hh hk⟩
  | @inc x a r _ =>
    obtain ⟨hx,ha,hb⟩ := lower g r
    unfold Near at q
    rw [Nat.pow_succ 3 a] at q
    have small : x < 5 := by
      apply Nat.lt_of_not_ge
      intro h
      have d := Nat.pow_le_pow_left (show 5*(x+1) ≤ 6*x by omega) 3
      rw [Nat.mul_pow, Nat.mul_pow] at d
      omega
    have low : x ≤ a := by
      apply Nat.le_of_not_gt
      intro h
      have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      rcases this with h1 | h1 | h1 | h1 <;> subst x
      · omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 3) (show a ≤ 1 by omega)
        omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 3) (show a ≤ 2 by omega)
        omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 3) (show a ≤ 3 by omega)
        omega
    have high : a ≤ 3 := by
      apply Nat.le_of_not_gt
      intro h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ a by omega)
      have := Nat.pow_le_pow_left (show x+1 ≤ 5 by omega) 3
      omega
    have same : a = x := by
      have u : x = 1 ∨ x = 2 ∨ x = 3 := by omega
      have v : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases u with h|h|h <;> rcases v with k|k|k <;> subst x <;> subst a <;> omega
    subst a
    have u : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases u with h|h|h <;> subst x
    · exact ⟨1,.two⟩
    · exact ⟨0,.three⟩
    · exact ⟨2,ProductForm.times .two .two⟩

theorem formBound {h : Nat} (g : Good G) (t : ProductForm G n c h) :
    c % 3 = (2*h) % 3 ∧ 9^h * n^3 ≤ 8^h * 3^c := by
  induction t with
  | three => decide
  | two => decide
  | atom u v => exact ⟨v, (g _ _ u).2.2⟩
  | @times x y a b h j _ _ i k =>
    constructor
    · omega
    · rw [Nat.pow_add, Nat.mul_pow, Nat.pow_add, Nat.pow_add]
      calc
        _ = (9^h*x^3)*(9^j*y^3) := by ac_rfl
        _ ≤ (8^h*3^a)*(8^j*3^b) := Nat.mul_le_mul i.2 k.2
        _ = _ := by ac_rfl

theorem count_one {h : Nat} (g : Good G) (t : ProductForm G n c h)
    (q : Near n c) (r : c % 3 = 2) : h = 1 := by
  obtain ⟨cong, bound⟩ := formBound g t
  unfold Near at q
  have small : h < 4 := by
    apply Nat.lt_of_not_ge
    intro z
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le z
    rw [hd, Nat.pow_add, Nat.pow_add] at bound
    have m : 8^d ≤ 9^d := Nat.pow_le_pow_left (by decide) d
    have u := Nat.le_trans bound
      (Nat.mul_le_mul_right (3^c) (Nat.mul_le_mul_left (8^4) m))
    rw [Nat.mul_comm (9^4), Nat.mul_comm (8^4), Nat.mul_assoc, Nat.mul_assoc] at u
    have v := Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by decide))
    omega
  omega

def Pure (n c : Nat) : Prop := ∃ j, n = 3^j ∧ c = 3*j
def Single (G : System) (n c : Nat) : Prop :=
  ∃ m w j, ((m = 2 ∧ w = 2) ∨ G m w) ∧ n = m*3^j ∧ c = w+3*j

theorem combine (u : Single G x a) (v : Pure y b) : Single G (x*y) (a+b) := by
  obtain ⟨m,w,j,h,r,s⟩ := u
  obtain ⟨k,t,l⟩ := v
  exact ⟨m,w,j+k,h,by rw [r,t,Nat.pow_add,Nat.mul_assoc],by omega⟩

theorem extract {h : Nat} (t : ProductForm G n c h) :
    (h = 0 → Pure n c) ∧ (h = 1 → Single G n c) := by
  induction t with
  | three => exact ⟨fun _ => ⟨1,rfl,rfl⟩, fun h => by contradiction⟩
  | two => exact ⟨fun h => by contradiction, fun _ => ⟨2,2,0,.inl ⟨rfl,rfl⟩,rfl,rfl⟩⟩
  | @atom m w u _ =>
    exact ⟨fun h => by contradiction, fun _ => ⟨m,w,0,.inr u,by simp,by simp⟩⟩
  | @times x y a b h j _ _ i k =>
    constructor
    · intro s
      obtain ⟨r,hx,ha⟩ := i.1 (by omega)
      obtain ⟨l,hy,hb⟩ := k.1 (by omega)
      exact ⟨r+l,by rw [hx,hy,Nat.pow_add],by omega⟩
    · intro s
      by_cases u : h = 1
      · exact combine (i.2 u) (k.1 (by omega))
      rw [Nat.mul_comm,Nat.add_comm]
      exact combine (k.2 (by omega)) (i.1 (by omega))

-- Any witness strictly above 16/9 must spend its entire budget.
theorem fullCost {k : Nat} (g : Good G) (r : Rep G n c)
    (h : 16*3^k < 9*n) (bnd : c ≤ 3*k+2) : c = 3*k+2 ∧ Near n c := by
  have ineq := Nat.pow_lt_pow_left h (by decide : (3:Nat) ≠ 0)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 3] at ineq
  have eq : c = 3*k+2 := by
    by_cases s : c ≤ 3*k+1
    · have z := Nat.le_trans (lower g r).2.2
                         (Nat.pow_le_pow_right (by decide : 0 < 3) s)
      rw [Nat.pow_succ 3 (3*k)] at z
      omega
    omega
  refine ⟨eq, ?_⟩
  unfold Near
  rw [eq,Nat.pow_add]
  omega

-- Upper inclusion in Lemma 5, uniformly for every shift and every Good,
-- Eligible system (no finiteness assumption needed for this direction).
theorem top {k : Nat} (g : Good G) (e : Eligible G) (u : InK G n k)
    (hi : 16*3^k < 9*n) :
    n = 2*3^k ∨ ∃ m d, G m (3*d+2) ∧ n*3^d = m*3^k := by
  obtain ⟨l,c,r,bnd⟩ := u
  have hi' : 16*3^(k+l) < 9*(n*3^l) := by
    rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by decide))
  obtain ⟨eq,q⟩ := fullCost g r hi' bnd
  obtain ⟨h,hf⟩ := nearProduct g e r q
  obtain ⟨m,w,j,hg,prod,cost⟩ := (extract hf).2 (count_one g hf q (by omega))
  rcases hg with ⟨h1,h2⟩|seed
  · left
    have t : j = k+l := by omega
    rw [h1,t,Nat.pow_add,← Nat.mul_assoc] at prod
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) prod
  · right
    let d := w/3
    have hd : w = 3*d+2 := by unfold d; omega
    have hj : j+d = k+l := by omega
    refine ⟨m,d,by rw [← hd]; exact seed,?_⟩
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 3) (n := l))
    calc
      _ = (n*3^l)*3^d := by ac_rfl
      _ = m*3^j*3^d := by rw [prod]
      _ = _ := by rw [Nat.mul_assoc,← Nat.pow_add,hj,Nat.pow_add,Nat.mul_assoc]

def Empty : System := fun _ _ => False
def With17 : System := fun n c => n = 17 ∧ c = 8

theorem emptyGood : Good Empty := fun _ _ h => False.elim h
theorem emptyEligible : Eligible Empty := fun _ _ h => False.elim h
theorem with17Good : Good With17 := by
  intro m w h
  obtain ⟨rfl,rfl⟩ := h
  decide
theorem with17Eligible : Eligible With17 := by
  intro m w h _
  obtain ⟨rfl,rfl⟩ := h
  decide

theorem separation : ¬ InK Empty 17 2 ∧ InK With17 17 2 := by
  constructor
  · intro h
    rcases top emptyGood emptyEligible h (by decide) with bad|⟨_,_,bad,_⟩
    · contradiction
    · exact bad
  · exact ⟨0,8,Rep.atom (show With17 17 8 from ⟨rfl,rfl⟩),by decide⟩

theorem scale (p : Rep G n c) (d : Nat) : Rep G (n*3^d) (c+3*d) := by
  induction d with
  | zero => simpa using p
  | succ d ih =>
    have t : Rep G 3 3 := .inc (.inc .unit)
    rw [Nat.pow_succ, ← Nat.mul_assoc, show c+3*(d+1)=c+3*d+3 by omega]
    exact .times ih t

-- The lower inclusion, at the endpoints and at the freely prescribed points.
theorem twoMem : InK G 2 0 := ⟨0,2,Rep.inc .unit,by decide⟩

theorem sixteenMem : InK G 16 2 := by
  have t : Rep G 2 2 := .inc .unit
  exact ⟨0,8,Rep.times (.times t t) (.times t t),by decide⟩

theorem top_iff {k : Nat} (g : Good G) (e : Eligible G) (hi : 16*3^k < 9*n) :
    InK G n k ↔ n = 2*3^k ∨ ∃ m d, G m (3*d+2) ∧ n*3^d = m*3^k := by
  refine ⟨fun h => top g e h hi, ?_⟩
  rintro (h|⟨m,d,u,h⟩)
  · refine ⟨0,2+3*k,?_,by omega⟩
    rw [h,Nat.pow_zero,Nat.mul_one]
    exact scale (Rep.inc .unit) k
  · refine ⟨d,3*d+2+3*k,?_,by omega⟩
    rw [h]
    exact scale (Rep.atom u) k

theorem max_bound {k : Nat} (g : Good G) (u : InK G n k) : n ≤ 2*3^k := by
  by_cases a : InK Empty n k
  · by_cases h : 16*3^k < 9*n
    · rcases top emptyGood emptyEligible a h with eq|⟨_,_,impossible,_⟩
      · exact Nat.le_of_eq eq
      · exact False.elim impossible
    · omega
  obtain ⟨m,w,r,_,z⟩ := localization g u a
  have h := (g m w r).2.2
  have bound : n^3 * 3^w ≤ (2*3^k)^3 * 3^w := by
    calc
      _ ≤ m^3 * 3^(3*k+2) := z
      _ = 9*m^3 * 3^(3*k) := by rw [Nat.pow_add, show (3:Nat)^2 = 9 by decide]; ac_rfl
      _ ≤ 8*3^w * 3^(3*k) := Nat.mul_le_mul_right _ h
      _ = _ := by rw [raise]; ac_rfl
  have le := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by decide))
  exact Nat.le_of_not_gt fun h' => Nat.not_le_of_lt (Nat.pow_lt_pow_left h' (by decide : (3:Nat) ≠ 0)) le

-- A code (m,l) stands for the positive rational m / 3^l.
-- Zero is common to all K and is not needed in comparisons.
def codeLe (m l n k : Nat) : Prop := m * 3^k ≤ n * 3^l

theorem cross {k m l : Nat}
    (h : n^3 * 3^(3*l+2) ≤ m^3 * 3^(3*k+2)) : codeLe n k m l := by
  rw [Nat.pow_add, Nat.pow_add 3 (3*k), ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  have u := Nat.le_of_mul_le_mul_right h (by decide)
  rw [← raise, ← raise] at u
  exact Nat.le_of_not_gt fun z => Nat.not_le_of_lt
    (Nat.pow_lt_pow_left z (by decide : (3:Nat) ≠ 0)) u

theorem chain {k m l a b : Nat} (h : codeLe n k m l) (h' : codeLe m l a b) :
    codeLe n k a b := by
  apply Nat.le_of_mul_le_mul_right (c := 3^l) _ (Nat.pow_pos (by decide))
  calc
    _ = n * 3^l * 3^b := by ac_rfl
    _ ≤ m * 3^k * 3^b := Nat.mul_le_mul_right _ h
    _ = m * 3^b * 3^k := by ac_rfl
    _ ≤ a * 3^l * 3^k := Nat.mul_le_mul_right _ h'
    _ = _ := by ac_rfl

-- Natural indices here are zero-based. I is the indicator predicate.
def family (Base : System) (M L : Nat → Nat) (I : Nat → Prop) : System :=
  fun v w => Base v w ∨ ∃ i, I i ∧ v = M i ∧ w = 3*L i+2

-- Hypotheses supplied by the construction in Sections 5-7.
structure Data where
  Base : System
  M : Nat → Nat
  L : Nat → Nat
  baseGood : Good Base
  extra : ∀ i, 6 ≤ M i ∧ M i ≤ 2 * 3^(L i)
  desc : ∀ i j, i < j → M j * 3^(L i) < M i * 3^(L j)
  fresh : ∀ i, ¬InK (family Base M L (fun j => j < i)) (M i) (L i)

variable (D : Data) (I J : Nat → Prop)
abbrev systemOf := family D.Base D.M D.L I
abbrev member (m l : Nat) := InK (systemOf D I) m l

theorem dataGood : Good (systemOf D I) := by
  intro m w h
  rcases h with h|⟨i,_,rfl,rfl⟩
  · exact D.baseGood _ _ h
  have ⟨f,bnd⟩ := D.extra i
  refine ⟨f, by omega, ?_⟩
  have u := Nat.pow_le_pow_left bnd 3
  rw [raise] at u
  rw [Nat.pow_add]
  omega

theorem support {k : Nat} (p : member D I n k) (q : ¬member D J n k) :
    ∃ i, I i ∧ ¬ J i ∧ codeLe n k (D.M i) (D.L i) := by
  obtain ⟨m,w,r,s,z⟩ := localization (dataGood D I) p q
  rcases r with h | ⟨i,hi,rfl,rfl⟩
  · exact False.elim (s (.inl h))
  refine ⟨i,hi,?_,cross z⟩
  exact fun v => s (.inr ⟨i,v,rfl,rfl⟩)

theorem read (i : Nat) : member D I (D.M i) (D.L i) ↔ I i := by
  constructor
  · intro h
    obtain ⟨j,u,v,w⟩ := support D I (fun j => j < i) h (D.fresh i)
    have : i = j := by
      by_cases lt : i < j
      · exact False.elim (Nat.not_le_of_lt (D.desc i j lt) w)
      omega
    exact this.symm ▸ u
  · intro p
    refine ⟨0,3*D.L i+2,?_,by omega⟩
    rw [Nat.pow_zero, Nat.mul_one]
    exact Rep.atom (.inr ⟨i,p,rfl,rfl⟩)

theorem inclusion :
    (∀ n k, member D I n k → member D J n k) ↔ (∀ i, I i → J i) := by
  constructor
  · intro h i p
    exact (read D J i).mp (h _ _ ((read D I i).mpr p))
  · intro sub n k h
    refine monotoneK (G := systemOf D I) (H := systemOf D J) ?_ h
    rintro m w (p|⟨i,v,r,s⟩)
    · exact .inl p
    · exact .inr ⟨i,sub i v,r,s⟩

def diff (P Q : Prop) := (P ∧ ¬ Q) ∨ (Q ∧ ¬ P)

theorem largest (d : Nat) (atD : diff (I d) (J d))
    (first : ∀ i, diff (I i) (J i) → d ≤ i) :
    diff (member D I (D.M d) (D.L d)) (member D J (D.M d) (D.L d)) ∧
    ∀ n k, diff (member D I n k) (member D J n k) → codeLe n k (D.M d) (D.L d) := by
  constructor
  · rw [read,read]
    exact atD
  · intro n k h
    have witness : ∃ i, diff (I i) (J i) ∧ codeLe n k (D.M i) (D.L i) := by
      rcases h with ⟨p,q⟩ | ⟨p,q⟩
      · obtain ⟨i,u,v,w⟩ := support D I J p q
        exact ⟨i,.inl ⟨u,v⟩,w⟩
      · obtain ⟨i,u,v,w⟩ := support D J I p q
        exact ⟨i,.inr ⟨u,v⟩,w⟩
    obtain ⟨i,hi,w⟩ := witness
    have le := first i hi
    by_cases h : d = i
    · exact h.symm ▸ w
    exact chain w (Nat.le_of_lt (D.desc d i (by omega)))

-- Section 7. Elementary ternary digit lemmas, without floating point logs.
def ds (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 3 + ds (n/3)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem dsEq (n : Nat) : ds n = n % 3 + ds (n/3) := by
  by_cases h : n = 0
  · subst n; simp
  · rw [ds, dite_eq_right h]

theorem dsZero : ds 0 = 0 := by rw [ds]; simp

theorem dsSmall (x d : Nat) (h : d < 3) : ds (3*x+d) = d + ds x := by
  rw [dsEq, show (3*x+d)%3 = d by omega, show (3*x+d)/3 = x by omega]

theorem dsInc (x : Nat) : ds (x+1) ≤ ds x+1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x = 0
    · subst x; rw [dsEq 1,dsZero]; decide
    have z := ih (x/3) (by omega)
    rw [dsEq (x+1), dsEq x]
    by_cases t : x%3 = 2
    · rw [show (x+1)/3 = x/3+1 by omega]; omega
    · rw [show (x+1)/3 = x/3 by omega]; omega

theorem dsStep (x r : Nat) : ds (x+r) ≤ ds x+r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [← Nat.add_assoc]
    have := dsInc (x+r)
    omega

theorem dsAdd (x y : Nat) : ds (x+y) ≤ ds x + ds y := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases h : y = 0
    · subst y; simp
    have z := ih (y/3) (by omega) (x/3)
    have b := dsStep (x+3*(y/3)) (y%3)
    rw [show x+3*(y/3)+y%3=x+y by omega, dsEq (x+3*(y/3)),
      show (x+3*(y/3))%3 = x%3 by omega,
      show (x+3*(y/3))/3 = x/3 + y/3 by omega] at b
    rw [dsEq x,dsEq y]
    omega

theorem dsCopies (x d : Nat) : ds (x*d) ≤ ds x*d := by
  induction d with
  | zero => simp [dsZero]
  | succ d ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    have := dsAdd (x*d) x
    omega

theorem dsTriple (x : Nat) : ds (3*x) = ds x := by
  simpa using dsSmall x 0 (by decide)

theorem dsMul (x y : Nat) : ds (x*y) ≤ ds x * ds y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h : y = 0
    · subst y; simp [dsZero]
    have z := ih (y/3) (by omega)
    have b := dsAdd (3*(x*(y/3))) (x*(y%3))
    rw [show 3*(x*(y/3)) + x*(y%3) = x*y by
          rw [show 3*(x*(y/3)) = x*(3*(y/3)) by ac_rfl, ← Nat.mul_add, Nat.div_add_mod],
        dsTriple] at b
    have v := dsCopies x (y%3)
    rw [dsEq y, Nat.mul_add]
    omega

theorem dsShift (x l : Nat) : ds (x*3^l) = ds x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 3, dsTriple, ih]

theorem dsPos (p : 0 < x) : 0 < ds x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [dsEq]
    by_cases h : x < 3
    · omega
    have := ih (x/3) (by omega) (by omega)
    omega

theorem treeDigits {B : Nat} (g : Good G) (big : 3 ≤ B)
    (labels : ∀ m w, G m w → ds m ≤ B) (p : Rep G n c) :
    ∃ h : Nat, 9^h * n^3 ≤ 8^h * 3^c ∧ ds n ≤ B^h := by
  induction p with
  | unit => exact ⟨0,by decide,by rw [dsEq,show 1/3=0 by rfl,dsZero]; simp⟩
  | @atom m w u => exact ⟨1,(g m w u).2.2,by simpa using labels m w u⟩
  | @times x a y b _ _ i j =>
    obtain ⟨h,f,z⟩ := i
    obtain ⟨k,u,v⟩ := j
    refine ⟨h+k,?_,?_⟩
    · rw [Nat.pow_add,Nat.mul_pow,Nat.pow_add,Nat.pow_add]
      calc
        _ = (9^h*x^3)*(9^k*y^3) := by ac_rfl
        _ ≤ (8^h*3^a)*(8^k*3^b) := Nat.mul_le_mul f u
        _ = _ := by ac_rfl
    · rw [Nat.pow_add]
      exact Nat.le_trans (dsMul x y) (Nat.mul_le_mul z v)
  | @inc x a r i =>
    obtain ⟨hx,ha,hb⟩ := lower g r
    obtain ⟨h,ineq,z⟩ := i
    by_cases low : x < 3
    · by_cases one : x = 1
      · subst x
        refine ⟨1,?_,?_⟩
        · have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ a+1 by omega)
          omega
        · rw [dsEq, show (1+1)/3=0 by rfl,dsZero,Nat.pow_one]
          omega
      have : x = 2 := by omega
      subst x
      have a2 : 2 ≤ a := by
        by_cases aa : a = 1
        · subst a; contradiction
        omega
      refine ⟨0,?_,?_⟩
      · have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ a+1 by omega)
        omega
      · change ds (3*1) ≤ 1
        rw [dsTriple,dsEq,show 1/3=0 by rfl,dsZero]; decide
    have small : 9*(x+1)^3 ≤ 8*3*x^3 := by
      have t := Nat.pow_le_pow_left (show 3*(x+1) ≤ 4*x by omega) 3
      rw [Nat.mul_pow, Nat.mul_pow] at t
      omega
    refine ⟨h+1,?_,?_⟩
    · rw [Nat.pow_succ 9 h,Nat.pow_succ 8 h,Nat.pow_succ 3 a]
      calc
        _ = 9^h*(9*(x+1)^3) := by ac_rfl
        _ ≤ 9^h*(8*3*x^3) := Nat.mul_le_mul_left _ small
        _ = (9^h*x^3)*(8*3) := by ac_rfl
        _ ≤ (8^h*3^a)*(8*3) := Nat.mul_le_mul_right _ ineq
        _ = _ := by ac_rfl
    · rw [Nat.pow_succ]
      have u := dsInc x
      have v := dsPos hx
      have w := Nat.mul_le_mul z big
      omega

theorem fewer {h k b : Nat} (hb : 0 < b) (vn : 3^k ≤ n) (cc : c ≤ 3*k+b)
    (z : 9^h * n^3 ≤ 8^h * 3^c) : h < 10*b := by
  have short : 9^h ≤ 8^h*3^b := by
    apply Nat.le_of_mul_le_mul_right (c := 3^(3*k)) _ (Nat.pow_pos (by decide))
    calc
      _ = 9^h * (3^k)^3 := by rw [Nat.mul_comm 3 k, Nat.pow_mul]
      _ ≤ 9^h * n^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vn _)
      _ ≤ 8^h * 3^c := z
      _ ≤ 8^h * 3^(3*k+b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cc)
      _ = _ := by rw [Nat.pow_add]; ac_rfl
  apply Nat.lt_of_not_ge
  intro u
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le u
  rw [hd,Nat.pow_add,Nat.pow_add 8] at short
  have high : 8^(10*b)*3^b < 9^(10*b) := by
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have m : 8^d ≤ 9^d := Nat.pow_le_pow_left (by decide) _
  have many : 8^(10*b)*8^d*3^b < 9^(10*b)*9^d := by
    calc
      _ = (8^(10*b)*3^b)*8^d := by ac_rfl
      _ ≤ (8^(10*b)*3^b)*9^d := Nat.mul_le_mul_left _ m
      _ < _ := Nat.mul_lt_mul_of_pos_right high (Nat.pow_pos (by decide))
  exact Nat.not_le_of_lt many short

def ones : Nat → Nat
| 0 => 1
| k+1 => 3 * ones k + 1

theorem onesSpec (k : Nat) :
    ds (ones k) = k+1 ∧ 2 * ones k + 1 = 3^(k+1) ∧
    3^k ≤ ones k ∧ ones k < 2 * 3^k := by
  induction k with
  | zero =>
    simp only [ones]
    rw [dsEq 1, show 1/3=0 by rfl, dsZero]
    decide
  | succ k i =>
    obtain ⟨d,f,l,h⟩ := i
    rw [ones, dsSmall _ _ (by decide), d, Nat.pow_succ 3 (k+1),Nat.pow_succ 3 k]
    rw [Nat.pow_succ] at f
    omega

theorem freshAt {B : Nat} (g : Good G) (big : 3 ≤ B)
    (labels : ∀ m w, G m w → ds m ≤ B) (i : Nat) :
    let k := B^(10*(3*i+2))
    ¬InK G (ones k) (k+i) := by
  intro k p
  obtain ⟨l,c,r,bnd⟩ := p
  obtain ⟨h,v,u⟩ := treeDigits g big labels r
  obtain ⟨d,_,lo,_⟩ := onesSpec k
  have small : h < 10*(3*i+2) := by
    apply fewer (k := k+l) (by omega) _ _ v
    · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ lo
    · omega
  rw [dsShift,d] at u
  have : B^h < k := Nat.pow_lt_pow_right (by omega) small
  omega

-- Explicit sequence, with index i in Lean corresponding to i+1 in the paper.
def budget (B i : Nat) := B^(10*(3*(i+1)+2))
def cap (B : Nat) : Nat → Nat
| 0 => B
| i+1 => budget (cap B i) i + 1

def digitsAt (B i : Nat) := budget (cap B i) i
def num (B i : Nat) := ones (digitsAt B i)
def den (B i : Nat) := digitsAt B i + (i+1)

theorem capMono (B : Nat) {i j : Nat} (le : i ≤ j) : cap B i ≤ cap B j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j + 1
    · subst i; exact Nat.le_refl _
    have prev := ih (by omega)
    rw [cap]
    have z : cap B j ≤ budget (cap B j) j := Nat.le_self_pow (by omega) _
    omega

theorem dBig {B : Nat} (big : 3 ≤ B) (i : Nat) : 3 ≤ digitsAt B i := by
  have u := capMono B (Nat.zero_le i)
  rw [cap] at u
  exact Nat.le_trans (Nat.le_trans big u) (Nat.le_self_pow (by omega) _)

theorem num_bounds {B : Nat} (big : 3 ≤ B) (i : Nat) :
    6 ≤ num B i ∧ 3^(digitsAt B i) < num B i ∧ num B i < 2 * 3^(digitsAt B i) := by
  have d := dBig big i
  have p := Nat.pow_le_pow_right (by decide : 0 < 3) d
  obtain ⟨_,z,_,u⟩ := onesSpec (digitsAt B i)
  rw [Nat.pow_succ] at z
  unfold num
  omega

theorem within {B : Nat} (big : 3 ≤ B) (i : Nat) :
    3^(den B i) < num B i * 3^(i+1) ∧ num B i * 3^(i+1) < 2 * 3^(den B i) := by
  obtain ⟨_,a,b⟩ := num_bounds big i
  unfold den
  rw [Nat.pow_add, ← Nat.mul_assoc]
  exact ⟨Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (by decide)),
    Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (by decide))⟩

theorem descending {B : Nat} (big : 3 ≤ B) {i j : Nat} (lt : i < j) :
    num B j * 3^(den B i) < num B i * 3^(den B j) := by
  obtain ⟨_,lo,_⟩ := num_bounds big i
  obtain ⟨_,_,hi⟩ := num_bounds big j
  have sc : 2 * 3^(i+1) ≤ 3^(j+1) := by
    rw [Nat.pow_succ 3 j]
    have := Nat.pow_le_pow_right (by decide : 0 < 3) lt
    omega
  unfold den
  rw [Nat.pow_add, Nat.pow_add 3 (digitsAt B j)]
  calc
    _ < (2*3^(digitsAt B j)) * (3^(digitsAt B i) * 3^(i+1)) :=
      Nat.mul_lt_mul_of_pos_right hi (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    _ = (3^(digitsAt B i) * 3^(digitsAt B j)) * (2*3^(i+1)) := by ac_rfl
    _ ≤ (num B i * 3^(digitsAt B j)) * 3^(j+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_of_lt lo)) sc
    _ = _ := by ac_rfl

theorem optionalBound {B : Nat} (big : 3 ≤ B) (i : Nat) :
    6 ≤ num B i ∧ num B i ≤ 2 * 3^(den B i) := by
  obtain ⟨lo,_,hi⟩ := num_bounds big i
  exact ⟨lo,Nat.le_trans (Nat.le_of_lt hi)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold den; omega)))⟩

theorem optionalGood {m l : Nat} (f : 6 ≤ m) (bnd : m ≤ 2*3^l) :
    6 ≤ m ∧ 0 < 3*l+2 ∧ 9*m^3 ≤ 8*3^(3*l+2) := by
  have z := Nat.pow_le_pow_left bnd 3
  rw [raise] at z
  rw [Nat.pow_add]
  omega

def explicit {B : Nat} (g : Good G) (big : 3 ≤ B)
    (labels : ∀ m w, G m w → ds m ≤ B) : Data where
  Base := G
  M := num B
  L := den B
  baseGood := g
  extra := optionalBound big
  desc := fun _ _ lt => descending big lt
  fresh := by
    intro i
    have basic := capMono B (Nat.zero_le i)
    rw [cap] at basic
    apply freshAt (B := cap B i) _ (by omega) _ (i+1)
    · rintro m w (u|⟨j,_,rfl,rfl⟩)
      · exact g _ _ u
      exact optionalGood (optionalBound big j).1 (optionalBound big j).2
    · rintro m w (u|⟨j,lt,rfl,rfl⟩)
      · exact Nat.le_trans (labels m w u) basic
      have h := capMono B (show j+1 ≤ i from lt)
      rw [cap] at h
      rw [num, (onesSpec _).1]
      exact h

-- Instantiate the construction for any finite list of prescribed triadic points.
abbrev Points := List (Nat × Nat)
variable {E : Points}

def Allowed (E : Points) : Prop :=
  ∀ m k, (m,k) ∈ E → 16*3^k < 9*m ∧ m < 2*3^k

def initial (E : Points) : System :=
  fun m w => ∃ k, (m,k) ∈ E ∧ w = 3*k+2

def start : Points → Nat
| [] => 3
| (m,_) :: t => max (ds m) (start t)

theorem startBig (E : Points) : 3 ≤ start E := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons p t ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem startBound (E : Points) : ∀ m w, initial E m w → ds m ≤ start E := by
  induction E with
  | nil => rintro m w ⟨k,h,_⟩; simp at h
  | cons p t ih =>
    rintro m w ⟨k,h,rfl⟩
    rcases List.mem_cons.mp h with h|h
    · subst p; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih m (3*k+2) ⟨k,h,rfl⟩) (Nat.le_max_right _ _)

theorem initialGood (e : Allowed E) : Good (initial E) := by
  rintro m w ⟨k,f,rfl⟩
  obtain ⟨z,bnd⟩ := e _ _ f
  apply optionalGood _ (Nat.le_of_lt bnd)
  by_cases a : k < 2
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with h|h <;> subst k <;> omega
  have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ k by omega)
  omega

def make (e : Allowed E) : Data := explicit (initialGood e) (startBig E) (startBound E)

theorem restricted (e : Allowed E) : Eligible (systemOf (make e) I) := by
  rintro m w (h|⟨j,_,rfl,rfl⟩) _
  · change initial E m w at h
    obtain ⟨d,_,rfl⟩ := h
    omega
  omega

theorem prescribed (e : Allowed E) {k : Nat} (hi : 16*3^k < 9*n) :
    member (make e) I n k ↔ n = 2*3^k ∨ ∃ m d, (m,d) ∈ E ∧ n*3^d = m*3^k := by
  rw [member,top_iff (dataGood _ _) (restricted I e) hi]
  constructor
  · rintro (h | ⟨m,d,p,eq⟩)
    · exact .inl h
    rcases p with h|⟨j,_,rfl,wt⟩
    · change initial E m (3*d+2) at h
      obtain ⟨k',h',eq'⟩ := h
      have : k' = d := by omega
      subst k'
      exact .inr ⟨m,d,h',eq⟩
    have hh : (make e).L j = d := by omega
    have small := (within (startBig E) j).2
    change (make e).M j * 3^(j+1) < 2 * 3^((make e).L j) at small
    rw [hh] at small
    have tr := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ j+1 by omega)
    have few := Nat.mul_le_mul_left ((make e).M j) tr
    have lt : (make e).M j < 3^d := by omega
    have q := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by decide : 0 < 3) (n := k))
    rw [← eq, Nat.mul_comm (3^d)] at q
    have := Nat.lt_of_mul_lt_mul_right q
    omega
  · rintro (h|⟨m,d,p,eq⟩)
    · exact .inl h
    exact .inr ⟨m,d,.inl (show initial E m (3*d+2) from ⟨d,p,rfl⟩),eq⟩

-- A bound for all differing points when the first r coordinates agree.
theorem commonPrefix (e : Allowed E) (r : Nat) (same : ∀ i, i < r → (I i ↔ J i))
    {k : Nat} (p : member (make e) I n k) (q : ¬member (make e) J n k) :
    n * 3^(r+1) < 2 * 3^k := by
  obtain ⟨i,h,u,v⟩ := support (make e) I J p q
  have ri : r ≤ i := Nat.le_of_not_gt (fun z => u ((same i z).mp h))
  have t := (within (startBig E) i).2
  have bd : (make e).M i * 3^(r+1) < 2*3^((make e).L i) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) t
  suffices n * 3^(r+1) * 3^((make e).L i) < 2 * 3^k * 3^((make e).L i) from
    Nat.lt_of_mul_lt_mul_right this
  calc
    _ = n*3^((make e).L i)*3^(r+1) := by ac_rfl
    _ ≤ (make e).M i * 3^k * 3^(r+1) := Nat.mul_le_mul_right _ v
    _ = (make e).M i * 3^(r+1) * 3^k := by ac_rfl
    _ < 2*3^((make e).L i)*3^k := Nat.mul_lt_mul_of_pos_right bd (Nat.pow_pos (by decide))
    _ = _ := by ac_rfl

-- Local finiteness in (3), encoded without logarithms.
-- A real defect cutoff may be rounded upward to a natural number D.
def LocallyFinite (S : System) : Prop :=
  ∀ D : Nat, ∃ L : List (Nat × Nat),
    ∀ m w, S m w → 3^w ≤ 3^D*m^3 → (m,w) ∈ L

theorem indexBound {B : Nat} (big : 3 ≤ B) (i r : Nat)
    (low : 3^(3*den B i+2) ≤ 3^r * (num B i)^3) : i < r := by
  have ratio := (within big i).2
  have cube := Nat.pow_lt_pow_left ratio (by decide : (3:Nat) ≠ 0)
  rw [raise,raise] at cube
  rw [Nat.pow_add 3 (3*den B i)] at low
  apply Nat.lt_of_not_ge
  intro h
  have z := Nat.pow_le_pow_right (by decide : 0 < 3) (show r ≤ 3*(i+1) by omega)
  rw [Nat.mul_comm (3^r)] at low
  have := Nat.le_trans low (Nat.mul_le_mul_left _ z)
  omega

theorem finiteLabels (e : Allowed E) : LocallyFinite (systemOf (make e) I) := by
  intro r
  refine ⟨(E.map (fun c => (c.1,3*c.2+2))) ++
    ((List.range r).map (fun i => ((make e).M i,3*(make e).L i+2))), ?_⟩
  rintro m w (p|⟨i,_,rfl,rfl⟩) h
  · change initial E m w at p
    obtain ⟨k,v,rfl⟩ := p
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(m,k),v,rfl⟩))
  · have lt := indexBound (startBig E) i r h
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩))

-- Formula (5) is independent of the chosen triadic representative.
theorem samePoint {k m d : Nat} (eq : n * 3^d = m * 3^k) (p : InK G n k) :
    InK G m d := by
  obtain ⟨l,c,u,bnd⟩ := p
  have v := scale u d
  rw [show n * 3^l * 3^d = n*3^d*3^l by ac_rfl,eq, Nat.mul_assoc, ← Nat.pow_add] at v
  exact ⟨k+l,c+3*d,v,by omega⟩

-- The complete upper slice at the level of the expression criterion (5).
theorem slice (e : Allowed E) {k : Nat} (hi : 16*3^k ≤ 9*n) :
    member (make e) I n k ↔
    9*n = 16*3^k ∨ n = 2*3^k ∨ ∃ m d, (m,d) ∈ E ∧ n*3^d = m*3^k := by
  by_cases eq : 9*n = 16*3^k
  · have q : member (make e) I n k := by
      apply samePoint (n := 16) (k := 2) _ sixteenMem
      rw [← eq,Nat.mul_comm 9]
    exact ⟨fun _ => .inl eq, fun _ => q⟩
  rw [prescribed I e (by omega : 16*3^k < 9*n)]
  exact ⟨fun h => .inr h, fun h => h.resolve_left eq⟩

-- Conjunction of arithmetic assertions, specialized to the explicit family.
-- The topology and derived-set axioms are outside this theorem.
theorem arithmeticSummary (e : Allowed E) :
    Good (systemOf (make e) I) ∧ LocallyFinite (systemOf (make e) I) ∧
    (∀ n k, 16*3^k ≤ 9*n → (member (make e) I n k ↔
      9*n = 16*3^k ∨ n = 2*3^k ∨ ∃ m d, (m,d) ∈ E ∧ n*3^d = m*3^k)) ∧
    ((∀ n k, member (make e) I n k → member (make e) J n k) ↔ ∀ i, I i → J i) ∧
    (∀ i, 3^((make e).L i) < (make e).M i * 3^(i+1) ∧
      (make e).M i * 3^(i+1) < 2 * 3^((make e).L i) ∧
      (member (make e) I ((make e).M i) ((make e).L i) ↔ I i)) ∧
    (∀ d, diff (I d) (J d) → (∀ i, diff (I i) (J i) → d ≤ i) →
       diff (member (make e) I ((make e).M d) ((make e).L d))
            (member (make e) J ((make e).M d) ((make e).L d)) ∧
       ∀ n k, diff (member (make e) I n k) (member (make e) J n k) →
         codeLe n k ((make e).M d) ((make e).L d)) := by
  refine ⟨dataGood _ _, finiteLabels I e, fun _ _ h => slice I e h, inclusion _ I J,
    ?_, largest _ I J⟩
  intro i
  have u := within (startBig E) i
  exact ⟨u.1,u.2,read (make e) I i⟩


-- Lemma 2, discrete step. Cut G T n m c q: original value n, pruned value m,
-- remaining cost c, q successors removed, original marked inputs at least T. An unmarked successor has no
-- marked descendant, so its whole subtree may be used as an unchanged part.
inductive Cut (G : System) (T : Nat) : Nat → Nat → Nat → Nat → Prop
| keep {n c : Nat} : Rep G n c → Cut G T n n c 0
| times {n m c q v u a r : Nat} : Cut G T n m c q → Cut G T v u a r →
    Cut G T (n*v) (m*u) (c+a) (q+r)
| drop {n m c q : Nat} : T ≤ n → Cut G T n m c q → Cut G T (n+1) m c (q+1)

def Split (G : System) (n m c : Nat) : Prop :=
  ∃ A B a b, Rep G A a ∧ (Rep G B b ∨ (B = 1 ∧ b = 0)) ∧
    n = B*(A+1) ∧ m = B*A ∧ c = a+b

theorem splitTimes {m v a : Nat} (s : Split G n m c) (p : Rep G v a) :
    Split G (n*v) (m*v) (c+a) := by
  obtain ⟨A,B,x,y,U,V,rfl,rfl,rfl⟩ := s
  refine ⟨A,B*v,x,y+a,U,.inl ?_,by ac_rfl,by ac_rfl,by omega⟩
  rcases V with t|⟨rfl,rfl⟩
  · exact .times t p
  · simpa using p

theorem pruning {m q T : Nat} (g : Good G) (p : Cut G T n m c q) :
    Rep G n (c+q) ∧ Rep G m c ∧ m ≤ n ∧
    (q = 0 → m = n) ∧ (0 < q → m < n) ∧ (q = 1 → Split G n m c) := by
  induction p with
  | keep h =>
    exact ⟨h,h,Nat.le_refl _,fun _ => rfl,by omega,by omega⟩
  | @drop n m c q _ _ ih =>
    obtain ⟨u,v,h,z,_,_⟩ := ih
    refine ⟨.inc u,v,by omega,by omega,by omega,?_⟩
    intro hq
    rw [z (by omega)]
    exact ⟨n,1,c,0,by simpa [show q = 0 by omega] using u,
        .inr ⟨rfl,rfl⟩,by simp,by simp,rfl⟩
  | @times n m c q v u a r _ _ ih jh =>
    obtain ⟨s,t,h,z,hq,sq⟩ := ih
    obtain ⟨p,w,i,y,hr,sr⟩ := jh
    refine ⟨by rw [show c+a+(q+r) = c+q+(a+r) by omega]; exact .times s p,
      .times t w,Nat.mul_le_mul h i,?_,?_,?_⟩
    · intro h0
      rw [z (by omega),y (by omega)]
    · intro h0
      by_cases e : q = 0
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
          (Nat.mul_lt_mul_of_pos_left (hr (by omega)) (lower g s).1)
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hq (by omega)) (lower g w).1)
          (Nat.mul_le_mul_left _ i)
    · intro h1
      by_cases e : q = 0
      · rw [← z e,Nat.mul_comm m v,Nat.mul_comm m u,Nat.add_comm c a]
        exact splitTimes (sr (by omega)) t
      · rw [← y (by omega)]
        exact splitTimes (sq (by omega)) w

-- Uniform squeeze: if all marked inputs are at least T > 0,
-- the original/pruned ratio lies between 1 and (1 + 1/T)^q.
theorem squeeze {m q T : Nat} (p : Cut G T n m c q) :
    n*T^q ≤ m*(T+1)^q := by
  induction p with
  | keep h => exact Nat.le_refl _
  | @drop n m c q bound _ ih =>
    have u : (n+1)*T ≤ n*(T+1) := by rw [Nat.add_mul,Nat.mul_add]; omega
    calc
      (n+1)*T^(q+1) = (n+1)*T*T^q := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ n*(T+1)*T^q := Nat.mul_le_mul_right _ u
      _ = n*T^q*(T+1) := by ac_rfl
      _ ≤ m*(T+1)^q*(T+1) := Nat.mul_le_mul_right _ ih
      _ = m*(T+1)^(q+1) := by rw [Nat.pow_succ]; ac_rfl
  | @times n m c q v u a r _ _ i j =>
    calc
      n*v*T^(q+r) = n*T^q*(v*T^r) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ m*(T+1)^q*(u*(T+1)^r) := Nat.mul_le_mul i j
      _ = m*u*(T+1)^(q+r) := by rw [Nat.pow_add]; ac_rfl


-- Stable cost at a positive integer. It is attained at some shift and
-- bounds the normalized cost of every expression at every shift.
def Stable (G : System) (n s : Nat) : Prop :=
  (∃ d, Rep G (n*3^d) (s+3*d)) ∧
  ∀ d c, Rep G (n*3^d) c → s+3*d ≤ c

theorem unitSteps (G : System) (n : Nat) : Rep G (n+1) (n+1) := by
  induction n with
  | zero => exact .unit
  | succ _ ih => exact .inc ih

theorem shiftBound {d : Nat} (g : Good G) (p : 0 < n) (r : Rep G (n*3^d) c) :
    3*d ≤ c := by
  have u := (lower g r).2.2
  rw [raise] at u
  have le := Nat.le_trans (Nat.le_mul_of_pos_left (3^(3*d)) (Nat.pow_pos p)) u
  apply Nat.le_of_not_lt
  intro lt
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) lt) le

theorem stableExists (g : Good G) (p : 0 < n) : ∃ s, Stable G n s := by
  suffices ∀ s : Nat, (∃ d, Rep G (n*3^d) (s+3*d)) → ∃ v, Stable G n v by
    apply this n
    refine ⟨0,?_⟩
    cases n with
    | zero => contradiction
    | succ k => simpa using unitSteps G k
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro h
    by_cases lb : ∀ d c, Rep G (n*3^d) c → s+3*d ≤ c
    · exact ⟨s,h,lb⟩
    apply Classical.byContradiction
    intro none
    apply lb
    intro d c r
    have bnd := shiftBound g p r
    apply Nat.le_of_not_lt
    intro lt
    exact none (ih (c-3*d) (by omega) ⟨d,by rwa [Nat.sub_add_cancel bnd]⟩)

theorem uniqueStable {s t : Nat} (u : Stable G n s) (v : Stable G n t) : s = t := by
  obtain ⟨d,p⟩ := u.1
  obtain ⟨e,q⟩ := v.1
  have := u.2 e _ q
  have := v.2 d _ p
  omega

theorem eventual {s : Nat} (u : Stable G n s) :
    ∃ d, ∀ e, d ≤ e → Rep G (n*3^e) (s+3*e) ∧
      ∀ c, Rep G (n*3^e) c → s+3*e ≤ c := by
  obtain ⟨d,p⟩ := u.1
  refine ⟨d,?_⟩
  intro e h
  refine ⟨?_,u.2 e⟩
  have t := scale p (e-d)
  rwa [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le h,
    show s+3*d+3*(e-d) = s+3*e by omega] at t

theorem stableCriterion {s k : Nat} (u : Stable G n s) : InK G n k ↔ s ≤ 3*k+2 := by
  constructor
  · rintro ⟨d,c,t,h⟩
    have := u.2 d c t
    omega
  · intro h
    obtain ⟨d,p⟩ := u.1
    exact ⟨d,s+3*d,p,by omega⟩

theorem stableProduct {s t w : Nat} (u : Stable G x s) (v : Stable G y t)
    (z : Stable G (x*y) w) : w ≤ s+t := by
  obtain ⟨d,p⟩ := u.1
  obtain ⟨e,q⟩ := v.1
  have h : Rep G (x*y*3^(d+e)) (s+3*d+(t+3*e)) := by
    rw [Nat.pow_add,show x*y*(3^d*3^e) = x*3^d*(y*3^e) by ac_rfl]
    exact .times p q
  have := z.2 _ _ h
  omega


theorem stableOne (g : Good G) : Stable G 1 0 := by
  refine ⟨⟨1,Rep.inc (Rep.inc .unit)⟩,?_⟩
  intro d c p
  simpa using (shiftBound (d := d) g (by decide : 0 < 1) p)

theorem stableShift {s : Nat} (u : Stable G n s) (r : Nat) :
    Stable G (n*3^r) (s+3*r) := by
  constructor
  · obtain ⟨d,p⟩ := u.1
    refine ⟨d,?_⟩
    have v := scale p r
    rwa [show n*3^d*3^r = n*3^r*3^d by ac_rfl,
      show s+3*d+3*r = s+3*r+3*d by omega] at v
  · intro d c p
    rw [Nat.mul_assoc, ← Nat.pow_add] at p
    have := u.2 _ _ p
    omega

-- If normalization leaves one cost unit of slack, any nonempty cut
-- must remove precisely one successor, and the pruned tree is optimal.
theorem oneLoss {s q d T m : Nat} (g : Good G) (u : Stable G n s)
    (p : Cut G T m (n*3^d) c q) (pos : 0 < q) (cost : c+q ≤ s+3*d+1) :
    q = 1 ∧ c = s+3*d ∧ Split G m (n*3^d) c := by
  obtain ⟨_,t,_,_,_,h⟩ := pruning g p
  have := u.2 _ _ t
  exact ⟨by omega,by omega,h (by omega)⟩

-- A cost-optimal pruned product gives an additive split, including the
-- case with no outside factor. The powers of 3 are already factored out.
theorem additive {s t w r l i j : Nat} (g : Good G)
    (u : Stable G x s) (v : Stable G y t) (z : Stable G (x*y) w)
    (p : Rep G (x*3^r) i) (q : Rep G (y*3^l) j ∨ (y*3^l = 1 ∧ j = 0))
    (cost : i+j = w+3*(r+l)) : s+t = w := by
  have left := u.2 r i p
  have right : t+3*l ≤ j := by
    rcases q with q|⟨h,e⟩
    · exact v.2 l j q
    have a := stableShift v l
    rw [h] at a
    have := uniqueStable a (stableOne g)
    omega
  have := stableProduct u v z
  omega

-- For every sufficiently large r there is a witness for the model point
-- y*(x*3^r+1) before denominator normalization. The shift d on y
-- permits the factor y itself to be unstable.
theorem modelWitness {s t w : Nat}
    (u : Stable G x s) (v : Stable G y t) (eq : s+t = w) :
    ∃ d R, ∀ r, R ≤ r →
      Rep G (y*(x*3^r+1)*3^d) (w+1+3*(r+d)) := by
  obtain ⟨d,p⟩ := v.1
  obtain ⟨R,q⟩ := eventual u
  refine ⟨d,R,?_⟩
  intro r h
  rw [show y*(x*3^r+1)*3^d = y*3^d*(x*3^r+1) by ac_rfl,
      show w+1+3*(r+d) = t+3*d+(s+3*r+1) by omega]
  exact .times p (.inc (q r h).1)

theorem successorWitness {s : Nat} (u : Stable G n s) :
    ∃ R, ∀ r, R ≤ r → Rep G (n*3^r+1) (s+3*r+1) := by
  obtain ⟨R,h⟩ := eventual u
  exact ⟨R,fun r b => .inc (h r b).1⟩

#print axioms modelWitness
#print axioms successorWitness
#print axioms stableOne
#print axioms stableShift
#print axioms oneLoss
#print axioms additive

#print axioms stableExists
#print axioms uniqueStable
#print axioms eventual
#print axioms stableCriterion
#print axioms stableProduct

#print axioms squeeze
#print axioms pruning

#print axioms arithmeticSummary
#print axioms max_bound
#print axioms separation
#print axioms localization
#print axioms commonPrefix
#print axioms samePoint

end CompactAudit
