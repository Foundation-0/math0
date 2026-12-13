#include <inttypes.h>
#include <limits.h>
#include "reader.h"
#include "ramsey.h"
#include "flags.h"
#include "srg.h"

int main(int argc, char **argv) {
    require(argc <= 2, "usage: verify [file]");
    input = fopen(argc == 2 ? argv[1] : "certs/extremal.txt", "rb");
    require(input != NULL, "cannot open corpus");
    digest = sha_init();
    start("format");
    field(1);
    finish();
    verify_ramsey();
    verify_flags();
    verify_srg();
    start("end");
    field(records);
    finish();
    complete();
    return EXIT_SUCCESS;
}
