"""Extra runtime audit of verify_grothendieck.py. Not required for replay."""
import ast
from fractions import Fraction

filename = "verify_grothendieck.py"
with open(filename, encoding="utf-8") as f:
    tree = ast.parse(f.read(), filename)
locations = set()
executed = set()


def checked_division(x, y, line, column):
    executed.add((line, column))
    if not isinstance(x, Fraction) and not isinstance(y, Fraction):
        raise ValueError("division without a Fraction at line %d" % line)
    result = x/y
    if not isinstance(result, Fraction):
        raise ValueError("inexact division at line %d" % line)
    return result


class Instrument(ast.NodeTransformer):
    def visit_BinOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.Div):
            locations.add((node.lineno, node.col_offset))
            call = ast.Call(func=ast.Name(id="checked_division", ctx=ast.Load()),
                            args=[node.left, node.right, ast.Constant(node.lineno),
                                  ast.Constant(node.col_offset)], keywords=[])
            return ast.copy_location(call, node)
        return node


for n in ast.walk(tree):
    if (isinstance(n, ast.Assert)
            or isinstance(n, ast.Constant) and isinstance(n.value, (float, complex))
            or isinstance(n, ast.AugAssign) and isinstance(n.op, ast.Div)):
        raise ValueError("disallowed expression at line %d" % n.lineno)
module = ast.fix_missing_locations(Instrument().visit(tree))
exec(compile(module, filename, "exec"),
     {"__name__": "__main__", "checked_division": checked_division})
if executed != locations:
    raise ValueError("unexercised divisions %r" % (locations-executed,))
print("All %d division sites returned exact Fractions" % len(locations))
